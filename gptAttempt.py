from pysat.solvers import Minisat22
from pysat.formula import CNF, IDPool
from automata.fa.dfa import DFA
from utils import *


# Q2
def gen_aut(alphabet: str, pos: list[str], neg: list[str], k: int):
    cnf = CNF()
    vpool = IDPool()

    sigma_map = {letter: index for index, letter in enumerate(alphabet)}

    def state_to_var(state, is_final):
        return vpool.id((state, 'F' if is_final else 'I'))

    def transition_to_var(state1, state2, letter_index):
        return vpool.id((state1, state2, letter_index))

    # Contraintes pour les états initiaux et finaux
    initial_states = [state_to_var(state, False) for state in range(k)]
    cnf.append(initial_states)  # Au moins un état initial

    # Contraintes pour les transitions
    for state1 in range(k):
        for letter_index in range(len(alphabet)):
            transitions = [transition_to_var(state1, state2, letter_index) for state2 in range(k)]
            cnf.append(transitions)  # Au moins une transition pour chaque lettre et chaque état

    # Contraintes pour les exemples positifs
    for word in pos:
        for i in range(len(word)):
            letter_index = sigma_map[word[i]]
            transitions = [transition_to_var(state1, state2, letter_index)
                           for state1 in range(k) for state2 in range(k)]
            if i == 0:  # Le mot commence par cet état
                cnf.append(transitions)
            if i == len(word) - 1:  # Le mot finit par cet état
                final_states = [state_to_var(state2, True) for state2 in range(k)]
                cnf.append(final_states)

    # Contraintes pour les exemples négatifs
    for word in neg:
        for i in range(len(word)):
            letter_index = sigma_map[word[i]]
            neg_transitions = [-transition_to_var(state1, state2, letter_index)
                               for state1 in range(k) for state2 in range(k)]
            cnf.append(neg_transitions)

    # Résolution du problème SAT
    with Minisat22(bootstrap_with=cnf) as solver:
        if solver.solve():
            model = solver.get_model()

            # Interprétation du modèle pour construire le DFA
            states = {state for state in range(k)}
            initial_state = None
            final_states = set()
            transitions = {state: {} for state in range(k)}

            for state in range(k):
                if state_to_var(state, False) in model:
                    initial_state = state
                if state_to_var(state, True) in model:
                    final_states.add(state)

            for state1 in range(k):
                for state2 in range(k):
                    for letter_index, letter in enumerate(alphabet):
                        if transition_to_var(state1, state2, letter_index) in model:
                            if letter not in transitions[state1]:
                                transitions[state1][letter] = state2
                            else:
                                # Gérer l'erreur si multiple transitions pour un même état et lettre
                                raise ValueError("Multiple transitions for a single state and letter.")

            # Construction du DFA
            dfa = DFA(
                states=states,
                input_symbols=set(alphabet),
                transitions=transitions,
                initial_state=initial_state,
                final_states=final_states
            )

            return dfa
        else:
            return None


if __name__ == "__main__":
    # Instances de test
    POSITIVE_DFA_INSTANCES = [
        # L(A) = words of even length
        ('a', ['', 'aa', 'aaaaaa'], ['a', 'aaa', 'aaaaa'], 2),
        # L(A) = a^*
        ('ab', ['', 'a', 'aa', 'aaa', 'aaaa'], ['b', 'ab', 'ba', 'bab', 'aba'], 1),
        # L(A) = words with at least one b
        ('ab', ['b', 'ab', 'ba', 'abbb', 'abba'], ['', 'aaa', 'a', 'aa'], 2),
        # L(A) = words where every chain consecutive b's has length >= 2
        ('ab', ['', 'aa', 'aaaa', 'a', 'abb', 'bb', 'abba', 'bbbb', 'bbba', 'abbb'],
         ['b', 'aba', 'ba', 'ab', 'abbab', 'bbabbab', 'babba'], 3),
        # L(A) = {aa, ab, ba}
        ('ab', ['aa', 'ab', 'ba'], ['', 'a', 'b', 'bb', 'aaa', 'aba', 'bba'], 4),
        # L(A) = a^+ @ a^+ . a^+
        ('a@.', ['a@a.a', 'aa@a.a'],
         ['', '.', '..a', '.a', '@', '@.', '@.a', '@a', '@a.', '@a.a', '@aa', 'a', 'a.', 'a.a', 'a@',
          'a@.', 'a@.a', 'a@a', 'a@a.', 'a@aa', 'aa', 'aa.', 'aa.a', 'aaa'], 6), ]

    NEGATIVE_DFA_INSTANCES = [
        # L(A) = a^+
        ('a', ['a', 'aa', 'aaa'], [''], 1),
        # L(A) = {aa, ab, ba}
        ('ab', ['aa', 'ab', 'ba'], ['', 'a', 'b', 'bb', 'aaa', 'aba', 'bba'], 3),
        # L(A) = words whose 3rd last symbol (in the sense word[-3]) is b
        ('ab',
         ['abaa', 'baa', 'baaabba', 'baabbb', 'bab', 'babaa', 'babbab', 'babbb', 'bba', 'bbaa', 'bbab', 'bbabba', 'bbb',
          'bbba', 'bbbab', 'bbbb', 'bbbba', 'bbbbab'],
         ['', 'a', 'aa', 'aaa', 'b', 'ba', 'baaa', 'baaaa', 'baab', 'baba', 'bababb', 'babb', 'bb', 'bbaaa', 'bbaaba',
          'bbabb', 'bbbabb'], 7), ]

    for instance in POSITIVE_DFA_INSTANCES:
        alphabet, pos, neg, k = instance
        dfa = gen_aut(alphabet, pos, neg, k)
        if dfa is not None:
            show_automaton(dfa)

    print(" ")

    for instance in NEGATIVE_DFA_INSTANCES:
        alphabet, pos, neg, k = instance
        dfa = gen_aut(alphabet, pos, neg, k)
        if dfa is not None:
            show_automaton(dfa)
