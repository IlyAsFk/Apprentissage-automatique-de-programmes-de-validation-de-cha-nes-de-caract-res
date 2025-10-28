from utils import *
from tests import *

from automata.fa.fa import FA
from automata.fa.dfa import DFA
from automata.fa.nfa import NFA

from pysat.solvers import Minisat22, Minicard
from pysat.formula import CNF, CNFPlus, IDPool
from pysat.card import CardEnc

from utils import show_automaton
from pysat.card import EncType


def containsEmpty(instaces: list[str]) -> bool:
    for i in instaces:
        if i == '':
            return True
    return False

def construct_dfa_from_model(model, vpool, k, alphabet):
    states = {s for s in range(k)}
    initial_state = 0
    final_states = set()
    transitions = {s: {} for s in range(k)}

    for s in range(k):
        if vpool.id(s) in model: #si l'état s est acceptant
            final_states.add(s)
    #transitions
    for s1 in range(k):
        for letter in alphabet:
            for s2 in range(k):
                if vpool.id((s1, letter, s2)) in model: 
                    transitions[s1][letter] = s2
    dfa = DFA(
        states=states,
        input_symbols=set(alphabet),
        transitions=transitions,
        initial_state=initial_state,
        final_states=final_states,
        allow_partial = True,
    )

    return dfa

def construct_nfa_from_model(model, vpool, k, alphabet):
    states = {s for s in range(k)}
    initial_state = 0
    final_states = set()
    transitions = {s: {} for s in range(k)}

    for s in range(k):
        if vpool.id(s) in model: #si l'état s est acceptant
            final_states.add(s)
    for s1 in range(k):
        for letter in alphabet:
            for s2 in range(k):
                if vpool.id((s1, letter, s2)) in model: 
                    if letter not in transitions[s1]:
                        transitions[s1][letter] = set()
                    transitions[s1][letter].add(s2)
    nfa = NFA(
        states=states,
        input_symbols=set(alphabet),
        transitions=transitions,
        initial_state=initial_state,
        final_states=final_states,
    )
    return nfa


def ct_accepter_vide(vpool, cnf, pos,neg):
    """
    Contrainte --> forcer Y_0 à 1 si ensemble vide --> [Y_0] AND ...
    (empty) si '' -> l'état initial est acceptant pour les positifs  V(Y-p_0) = 1 et refusant pour les nég.
    """ 
    if containsEmpty(pos):
        cnf.append([vpool.id(0)])

    if containsEmpty(neg):
        cnf.append([-vpool.id(0)]) 
        

def ct_determinisme(vpool, cnf, k, alphabet):
    """ Applique la définition d'un automate déterministe : 
    Il ne doit y avoir qu'*au plus* une transition par lettre pour chaque états.
    Pour toute lettre l, pour tout états s1,s2, s'il existe une transition de s1 vers s2 par l,
    alors pour tout états s3 : il n'existe pas de transition de s1 vers s3 par l.
    """
    for lettre in alphabet:
        for s1 in range(k):
            for s2 in range(k):
                for s3 in range(k):
                    if s2 != s3:
                        cnf.append([-vpool.id((s1, lettre, s2)), -vpool.id((s1, lettre, s3))])
               
def ct_au_min_execution_par_état(vpool, cnf, k, alphabet, pos):
    """ Création de Z : Pour chq mot m en ième position des instances,
    pr chq lettre lu à l'execution e, pr chq état s
    il existe *AU MOINS* un état s vers lequel on transite pour l'exc e

    NB : 
    - pr les négatifs, on ne check pas ca pour les neg car sinon notre automate sera forcément complet
    """  
    for i, m in enumerate(pos): 
        if m != '': 
            for e in range(1,len(m)+1): 
                d =[]
                for s in range(k):
                    d.append(vpool.id((s, e, i,"P"))) 
                cnf.append(d)  

def ct_au_plus_execution_par_état(vpool, cnf, k, alphabet, instances):
    """ Création de Z : Pour chq mot m en ième position des instances,
    pr chq lettre lu à l'execution e, pr chq état s
    il existe *AU PLUS* un état s vers lequel on transite pour l'exc e
    NB : 
    - Contrainte pour assurer le déterminisme des exécutions pour un mot.
    - Il peut y avoir une exc pour les neg, mais comme les pos : au plus 1 exc
    """
    for type in instances:
        liste_mots = instances[type]
        for i, m in enumerate(liste_mots):
            if m != '': 
                for e in range(1,len(m)+1):
                    for s1 in range(k):
                        for s2 in range(k):
                            if s1 != s2:
                                cnf.append([-vpool.id((s1, e, i,type)), -vpool.id((s2, e, i,type))])
                                
def ct_transitions_executions(vpool, cnf, k, instances):
    """Début la chaine des excécutions : X -> Z
    NB : 
    Création de la 1er variable d'exécution Z_s,1,w lorsque j'ai lu la 1er lettre d'un mot 
    qd j'ai rien lu (e=0) alors je suis dans l'état initial (s=0).
    Dès que je lis la 1er lettre (e=1) alors je suis dans un état s (pt etre le meme que l'état initial)
    """
    #cas départ : si X_0,sig,s' -> Z_s',1,w
    for type in instances:
        liste_mots = instances[type]
        for i, m in enumerate(liste_mots):
            if m != '':  # si m est un string vide ('') on passe
                sig = m[0]  # on get la 1er lettre du mot
                for s2 in range(k):
                    #exécution de la 1er lettre du mot
                    cnf.append([-vpool.id((0, sig, s2)), vpool.id((s2, 1, i,type))]) #remplacer e=1 par une constante

    #cas général : X_s,sig,s' et Z_s,e,w alors Z_s',e+1,w
    """
    Si je me suis arrêté à l'état s à l'exc e et j'effectue une transition de s vers s' par sig 
    alors je suis à l'exc e+1 dans l'état s'.
    --> Contrainte : X_s,sig,s' et Z_s,e,w alors Z_s',e+1,w
    <=> -X V -Z V Z'
    
    Tel que : pour 1<=e<=len(m)-1
    """
    for type in instances:
        liste_mots = instances[type]
        for i, m in enumerate(liste_mots):
            if m != '': 
                # Le dernier n'a pas d'excécution en e+1, donc on le prend pas. 
                # La premiere lettre est déjà gérée plus haut
                for e in range(1,len(m)):
                    sig = m[e]  # on get la lettre suivante du mot
                    for s1 in range(k):
                        for s2 in range(k):                
                            cnf.append([-vpool.id((s1, e, i,type)), -vpool.id((s1, sig, s2)), vpool.id((s2, e+1, i,type))])
    
    """
    Assurer qu'il y a bien une transition entre 2 états quand il y a une exécution : 
        -> eviter par expl : V(X_0,sig,s')=0 -> V(Z_s',1,w)=1
    Si je dis que je ss à l'état s en e et en s' en e+1 alors il faut une transition entre s et s'
    ET... Z_s1,e,w et Z_s2,e+1,w alors X_s1,sig,s2
    """
    #Pour le cas de départ : si Z_s2,1,w -> X_0,m[first],s2
    for type in instances:
        liste_mots = instances[type]
        for i, m in enumerate(liste_mots):
            if m != '': 
                sig=m[0]
            for s2 in range(k):                
                cnf.append([-vpool.id((s2, 1, i,type)), vpool.id((0, sig, s2))])
    #Pour le cas général : si Z_s1,e,w et Z_s2,e+1,w alors X_s1,sig,s2 (pour 1<=e<=len(m)-1 et max(e+1)=len(m))
    for type in instances:
        liste_mots = instances[type]
        for i, m in enumerate(liste_mots):
            if m != '': 
                for e in range(1,len(m)): 
                    sig = m[e]  # on get la lettre suivante du mot
                    for s1 in range(k):
                        for s2 in range(k):                
                            cnf.append([-vpool.id((s1, e, i,type)), -vpool.id((s2, e+1, i,type)), vpool.id((s1, sig, s2))])
                                    
def ct_execution_finale_etats_acceptants(vpool, cnf, k, pos, neg):
    # Z -> Y pour les pos
    for i, m in enumerate(pos):
        if m != '': 
            last_exc = len(m)  # execution final
            for s in range(k):
                cnf.append([-vpool.id((s, last_exc, i,"P")), vpool.id(s)])
                
    # Z -> non Y pur les neg
    # Si Z_s,e,w,N alors V(Y_i)=0 tq i=s
    for i, m in enumerate(neg):
        if m != '': 
            last_exc = len(m) 
            for s in range(k):
                cnf.append([-vpool.id((s, last_exc, i,"N")), -vpool.id(s)])

def ct_nd_etats_acceptants(vpool, cnf, k, pos, neg):
    """
    Pour tout mot m positif en position i, toute lettre sig de ce mot m : 
    pour tout état s, pour l'exécution final ef : 
    si je suis à l'état s et qu'il n'existe pas pour tout mot négatifs en position i, 
    une exécution finale qui me mène à l'état s' tq s'=s par sig : 
    alors l'état s est acceptant.
    i.e : Z_s,ef,w,P et non Z_s',ef,w,N alors Y_s
    """

    # Création de A : A <-> Z et Y 
    for i, m in enumerate(pos):
        if m != '': 
            last_exc = len(m)
            for s in range(k):
                A = (s, last_exc, i)
                Z = (s, last_exc, i, "P")
                Y = (s)
                cnf.append([vpool.id(A), -vpool.id(Z), -vpool.id(Y)])
                cnf.append([-vpool.id(A), vpool.id(Z)])
                cnf.append([-vpool.id(A), vpool.id(Y)])
                
    #Pour tout mot pos, il existe au moins un A : V A            
    for i, m in enumerate(pos):
        if m != '': 
            last_exc = len(m)
            d=[]
            for s in range(k):
                A = (s, last_exc, i)
                d.append(vpool.id(A))
            cnf.append(d)
                                 
    # Z -> non Y pur les neg
    # Si Z_s,e,w,N alors V(Y_i)=0 tq i=s
    for i, m in enumerate(neg):
        if m != '': 
            last_exc = len(m) 
            for s in range(k):
                cnf.append([-vpool.id((s, last_exc, i,"N")), -vpool.id(s)])
                
def ct_aut_complet(vpool, cnf, k,alphabet):
    # QUESTION 4
    """
    Contrainte : Pour chaque état s1, pour chaque lettre l, pour chaque état s2, 
    il existe au moins une transition de s1 vers s2 par l
    """
    for s1 in range(k):
        for lettre in alphabet:
            d = []
            for s2 in range(k):
                d.append(vpool.id((s1, lettre, s2)))
            cnf.append(d)

def ct_au_plus_l_etat_acceptant(k, ell, vpool, cnf):
    # QUESTION 6
    lits = []
    for s1 in range(k):
        lits.append(vpool.id(s1))

    cnf.extend(CardEnc.atmost(lits=lits,bound=ell, encoding=EncType.seqcounter, vpool=vpool))

def ct_reversible(vpool, cnf, k, alphabet,instances): 
    # QUESTION 5
    """ Contrainte pour l'automate réversible : 
    Pour tout état q et lettre σ, il existe au plus un
    état q' tel que δ(q', σ) = q
    si X_s1,l,s2 alors non X_s3,l,s2 tq s1!=s3
    """
    for s2 in range(k):
        for lettre in alphabet:
            for s1 in range(k): 
                for s3 in range(k):
                    if(s1!=s3):
                        cnf.append([-vpool.id((s1, lettre, s2)), -vpool.id((s3, lettre, s2))])

# Q2
def gen_aut(alphabet: str, pos: list[str], neg: list[str], k: int) :
    vpool = IDPool(start_from=1)
    cnf = CNF()
    instances = {"P":pos,"N":neg}
    
    #Contrainte sur les états Y_s
    ct_accepter_vide(vpool, cnf, pos, neg)
    
    ct_determinisme(vpool, cnf, k, alphabet) 
            
    # Contrainte sur l'éxecution Z_s,e,w,i
    ct_au_min_execution_par_état(vpool, cnf, k, alphabet, pos)
    ct_au_plus_execution_par_état(vpool, cnf, k, alphabet, instances)
    
    # Contrainte sur la chaine des exécutions et les transitions responsables de ces exécutions  
    ct_transitions_executions(vpool, cnf, k, instances)
    
    # Contrainte sur les états exécutions -non-acceptantes
    ct_execution_finale_etats_acceptants(vpool, cnf, k, pos, neg)
    
    # Résolution
    m = Minisat22(use_timer=True)
    m.append_formula(cnf.clauses, no_return=False)
    solve = m.solve()
    print("solve = ", solve)
    #Contruction de l'automate
    if solve:
        model = m.get_model()
        dfa = construct_dfa_from_model(model, vpool, k, alphabet)
        print("DFA constructed successfully:")
        return dfa
    else:
        print("No solution found.")
        return None

# Q3
def gen_minaut(alphabet: str, pos: list[str], neg: list[str]) -> DFA:
    instances = {"P":pos,"N":neg} 

    min_k = 0
    solve = False

    while not solve:
        vpool = IDPool(start_from=1)
        cnf = CNF()     

        min_k += 1
        #Contrainte sur les états Y_s
        ct_accepter_vide(vpool, cnf, pos, neg)
 
        ct_determinisme(vpool, cnf, min_k, alphabet)
            
        # Contrainte sur l'éxecution Z_s,e,w,i
        ct_au_min_execution_par_état(vpool, cnf, min_k, alphabet, pos)
        ct_au_plus_execution_par_état(vpool, cnf, min_k, alphabet, instances)

        # Contrainte sur la chaine des exécutions et les transitions responsables de ces exécutions  
        ct_transitions_executions(vpool, cnf, min_k, instances)

        # Contrainte sur les états exécutions -non-acceptantes
        ct_execution_finale_etats_acceptants(vpool, cnf, min_k, pos, neg)

        # Résolution
        m = Minisat22(use_timer=True)
        m.append_formula(cnf.clauses, no_return=False)
        solve = m.solve()   
        
     
    print("solve = ", solve)
    #Contruction de l'automate
    if solve:
        print("min_k = ", min_k)
        model = m.get_model()
        dfa = construct_dfa_from_model(model, vpool, min_k, alphabet)
        print("DFA constructed successfully:")
        return dfa
    else:
        print("No solution found.")
        return None

# Q4
def gen_autc(alphabet: str, pos: list[str], neg: list[str], k: int) -> DFA:
    vpool = IDPool(start_from=1)
    cnf = CNF()
    instances = {"P":pos,"N":neg} 

    #Contrainte sur les états Y_s
    ct_accepter_vide(vpool, cnf, pos, neg)    
    ct_determinisme(vpool, cnf, k, alphabet)
    ct_aut_complet(vpool, cnf, k,alphabet)
            
    # Contrainte sur l'éxecution Z_s,e,w,i
    ct_au_min_execution_par_état(vpool, cnf, k, alphabet, pos)
    ct_au_plus_execution_par_état(vpool, cnf, k, alphabet, instances)
    
    # Contrainte sur la chaine des exécutions et les transitions responsables de ces exécutions  
    ct_transitions_executions(vpool, cnf, k, instances)
    
    # Contrainte sur les états exécutions -non-acceptantes
    ct_execution_finale_etats_acceptants(vpool, cnf, k, pos, neg)
    
    # Résolution
    m = Minisat22(use_timer=True)
    m.append_formula(cnf.clauses, no_return=False)
    solve = m.solve()
    print("solve = ", solve)
    #Contruction de l'automate
    if solve:
        model = m.get_model()
        dfa = construct_dfa_from_model(model, vpool, k, alphabet)
        print("DFA constructed successfully:")
        return dfa
    else:
        print("No solution found.")
        return None

# Q5
def gen_autr(alphabet: str, pos: list[str], neg: list[str], k: int) -> DFA :
    vpool = IDPool(start_from=1)
    cnf = CNF()
    instances = {"P":pos,"N":neg}
    
    #Contrainte sur les états Y_s
    ct_accepter_vide(vpool, cnf, pos, neg)
    
    ct_determinisme(vpool, cnf, k, alphabet)
            
    # Contrainte sur l'éxecution Z_s,e,w,i
    ct_au_min_execution_par_état(vpool, cnf, k, alphabet, pos)
    ct_au_plus_execution_par_état(vpool, cnf, k, alphabet, instances)
    
    # Contrainte sur la chaine des exécutions et les transitions responsables de ces exécutions  
    ct_transitions_executions(vpool, cnf, k, instances)
    
    # Contrainte sur les états exécutions -non-acceptantes
    ct_execution_finale_etats_acceptants(vpool, cnf, k, pos, neg)

    # Contrainte pour l'automate réversible
    ct_reversible(vpool, cnf, k, alphabet,instances)
    
    # Résolution
    m = Minisat22(use_timer=True)
    m.append_formula(cnf.clauses, no_return=False)
    solve = m.solve()
    print("solve = ", solve) 
    #Contruction de l'automate
    if solve:
        model = m.get_model()
        dfa = construct_dfa_from_model(model, vpool, k, alphabet)
        print("DFA constructed successfully:")
        return dfa
    else:
        print("No solution found.")
        return None


# Q6
def gen_autcard(alphabet: str, pos: list[str], neg: list[str], k: int, ell: int) -> DFA:
    vpool = IDPool(start_from=1)
    cnf = CNF()
    instances = {"P":pos,"N":neg} 
    
    #Contrainte sur les états Y_s
    ct_accepter_vide(vpool, cnf, pos, neg)
    
    ct_determinisme(vpool, cnf, k, alphabet)
            
    # Contrainte sur l'éxecution Z_s,e,w,i
    ct_au_min_execution_par_état(vpool, cnf, k, alphabet, pos)
    ct_au_plus_execution_par_état(vpool, cnf, k, alphabet, instances)
    
    # Contrainte sur la chaine des exécutions et les transitions responsables de ces exécutions  
    ct_transitions_executions(vpool, cnf, k, instances)
    
    # Contrainte sur les états exécutions -non-acceptantes
    ct_execution_finale_etats_acceptants(vpool, cnf, k, pos, neg)

    # NEW Contrainte : Au plus l états acceptants    
    ct_au_plus_l_etat_acceptant(k, ell, vpool, cnf)

    # Résolution
    m = Minisat22(use_timer=True)

    m.append_formula(cnf.clauses, no_return=False)

    solve = m.solve()
    print("solve = ", solve)
    #Contruction de l'automate
    if solve:
        model = m.get_model()
        dfa = construct_dfa_from_model(model, vpool, k, alphabet)
        print("DFA constructed successfully:")
        return dfa
    else:
        print("No solution found.")
        return None

# Q7
def gen_autn(alphabet: str, pos: list[str], neg: list[str], k: int) -> NFA:
    vpool = IDPool(start_from=1)
    cnf = CNF()
    instances = {"P":pos,"N":neg}
    
    #Contrainte sur les états Y_s
    ct_accepter_vide(vpool, cnf, pos, neg) 
            
    # Contrainte sur l'éxecution Z_s,e,w,i
    ct_au_min_execution_par_état(vpool, cnf, k, alphabet, pos)
    
    # Contrainte sur la chaine des exécutions et les transitions responsables de ces exécutions  
    ct_transitions_executions(vpool, cnf, k, instances)
    
    # Contrainte sur les états exécutions -non-acceptantes
    ct_nd_etats_acceptants(vpool, cnf, k, pos, neg)
    
    # Résolution
    m = Minisat22(use_timer=True)
    m.append_formula(cnf.clauses, no_return=False)
    solve = m.solve()
    print("solve = ", solve)
    #Contruction de l'automate
    if solve:
        model = m.get_model()
        nfa = construct_nfa_from_model(model, vpool, k, alphabet)
        print("NFA constructed successfully:")
        return nfa
    else:
        print("No solution found.")
        return None


def main():
    test_aut()
    test_minaut()
    test_autc()
    test_autr()
    test_autcard()
    test_autn()

if __name__ == '__main__':
    main()
    