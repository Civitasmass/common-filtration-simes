import Simes.Dual

namespace Simes.K3

open Tree Rule

def t0 : Tree 3 := leaf 0 (1/1)
def t1 : Tree 3 := leaf 1 (1/2)
def t2 : Tree 3 := leaf 2 (1/3)
def t3 : Tree 3 := branch (2/3) t1 t2
def t4 : Tree 3 := branch (1/2) t0 t3
def t5 : Tree 3 := leaf 1 (1/1)
def t6 : Tree 3 := branch (1/2) t5 t2
def t7 : Tree 3 := branch (2/3) t6 t2
def t8 : Tree 3 := branch (2/3) t4 t7

def tree := t8

def r0 : Rule 3 := row
  (fun _ => none)
  (fun _ => paid)
def r1 : Rule 3 := row
  (fun i => if i.val = 1 then some (1/3) else none)
  (fun i => if i.val = 1 then r0 else paid)
def r2 : Rule 3 := row
  (fun i => if i.val = 1 then some (0/1) else none)
  (fun i => if i.val = 1 then r0 else paid)
def r3 : Rule 3 := row
  (fun i => if i.val = 0 then some (2/9) else if i.val = 1 then some (2/3) else none)
  (fun i => if i.val = 0 then r1 else if i.val = 1 then r2 else paid)
def r4 : Rule 3 := row
  (fun i => if i.val = 0 then some (1/3) else none)
  (fun i => if i.val = 0 then r3 else paid)

def rule := r4
def g : Q := 2/3

end Simes.K3
