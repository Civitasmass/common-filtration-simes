import Simes.Dual

namespace Simes.K4

open Tree Rule

def t0 : Tree 4 := leaf 0 (1/1)
def t1 : Tree 4 := leaf 1 (1/2)
def t2 : Tree 4 := leaf 2 (1/3)
def t3 : Tree 4 := leaf 3 (1/4)
def t4 : Tree 4 := branch (3/4) t2 t3
def t5 : Tree 4 := branch (2/3) t1 t4
def t6 : Tree 4 := leaf 2 (1/2)
def t7 : Tree 4 := branch (2/3) t6 t3
def t8 : Tree 4 := branch (3/4) t7 t3
def t9 : Tree 4 := branch (3/4) t5 t8
def t10 : Tree 4 := branch (1/2) t0 t9
def t11 : Tree 4 := leaf 1 (1/1)
def t12 : Tree 4 := leaf 0 (1/2)
def t13 : Tree 4 := branch (1/2) t11 t12
def t14 : Tree 4 := branch (2/3) t13 t4
def t15 : Tree 4 := leaf 2 (1/1)
def t16 : Tree 4 := leaf 1 (1/3)
def t17 : Tree 4 := branch (1/3) t15 t16
def t18 : Tree 4 := branch (3/4) t17 t3
def t19 : Tree 4 := branch (1/2) t14 t18
def t20 : Tree 4 := branch (3/5) t10 t19
def t21 : Tree 4 := branch (2/3) t12 t4
def t22 : Tree 4 := branch (1/2) t11 t21
def t23 : Tree 4 := leaf 0 (1/3)
def t24 : Tree 4 := branch (1/3) t15 t23
def t25 : Tree 4 := branch (3/4) t24 t3
def t26 : Tree 4 := branch (2/3) t22 t25
def t27 : Tree 4 := branch (1/2) t15 t3
def t28 : Tree 4 := branch (2/3) t27 t3
def t29 : Tree 4 := branch (3/4) t28 t3
def t30 : Tree 4 := branch (3/4) t26 t29
def t31 : Tree 4 := branch (3/5) t20 t30

def tree := t31

def r0 : Rule 4 := row
  (fun _ => none)
  (fun _ => paid)
def r1 : Rule 4 := row
  (fun i => if i.val = 2 then some (1/4) else none)
  (fun i => if i.val = 2 then r0 else paid)
def r2 : Rule 4 := row
  (fun i => if i.val = 2 then some (0/1) else none)
  (fun i => if i.val = 2 then r0 else paid)
def r3 : Rule 4 := row
  (fun i => if i.val = 1 then some (3/16) else if i.val = 2 then some (1/2) else none)
  (fun i => if i.val = 1 then r1 else if i.val = 2 then r2 else paid)
def r4 : Rule 4 := row
  (fun i => if i.val = 1 then some (3/16) else none)
  (fun i => if i.val = 1 then r3 else paid)
def r5 : Rule 4 := row
  (fun i => if i.val = 1 then some (15/32) else none)
  (fun i => if i.val = 1 then r0 else paid)
def r6 : Rule 4 := row
  (fun i => if i.val = 2 then some (7/16) else none)
  (fun i => if i.val = 2 then r0 else paid)
def r7 : Rule 4 := row
  (fun i => if i.val = 1 then some (5/32) else none)
  (fun i => if i.val = 1 then r0 else paid)
def r8 : Rule 4 := row
  (fun i => if i.val = 0 then some (9/16) else if i.val = 1 then some (1/32) else if i.val = 2 then some (1/4) else none)
  (fun i => if i.val = 0 then r0 else if i.val = 1 then r6 else if i.val = 2 then r7 else paid)
def r9 : Rule 4 := row
  (fun i => if i.val = 1 then some (0/1) else none)
  (fun i => if i.val = 1 then r0 else paid)
def r10 : Rule 4 := row
  (fun i => if i.val = 1 then some (39/64) else if i.val = 2 then some (3/32) else none)
  (fun i => if i.val = 1 then r9 else if i.val = 2 then r2 else paid)
def r11 : Rule 4 := row
  (fun i => if i.val = 0 then some (11/32) else if i.val = 1 then some (21/64) else if i.val = 2 then some (11/16) else none)
  (fun i => if i.val = 0 then r5 else if i.val = 1 then r8 else if i.val = 2 then r10 else paid)
def r12 : Rule 4 := row
  (fun i => if i.val = 0 then some (11/64) else if i.val = 1 then some (11/32) else none)
  (fun i => if i.val = 0 then r4 else if i.val = 1 then r11 else paid)
def r13 : Rule 4 := row
  (fun i => if i.val = 2 then some (67/80) else none)
  (fun i => if i.val = 2 then r0 else paid)
def r14 : Rule 4 := row
  (fun i => if i.val = 1 then some (0/1) else if i.val = 2 then some (227/240) else none)
  (fun i => if i.val = 1 then r13 else if i.val = 2 then r2 else paid)
def r15 : Rule 4 := row
  (fun i => if i.val = 0 then some (253/960) else if i.val = 1 then some (23/240) else none)
  (fun i => if i.val = 0 then r0 else if i.val = 1 then r0 else paid)
def r16 : Rule 4 := row
  (fun i => if i.val = 2 then some (0/1) else none)
  (fun i => if i.val = 2 then r2 else paid)
def r17 : Rule 4 := row
  (fun i => if i.val = 0 then some (23/240) else if i.val = 1 then some (161/640) else if i.val = 2 then some (661/720) else none)
  (fun i => if i.val = 0 then r14 else if i.val = 1 then r15 else if i.val = 2 then r16 else paid)
def r18 : Rule 4 := row
  (fun i => if i.val = 2 then some (7/8) else none)
  (fun i => if i.val = 2 then r0 else paid)
def r19 : Rule 4 := row
  (fun i => if i.val = 0 then some (59/240) else none)
  (fun i => if i.val = 0 then r0 else paid)
def r20 : Rule 4 := row
  (fun i => if i.val = 0 then some (23/240) else if i.val = 1 then some (17/40) else if i.val = 2 then some (3/10) else none)
  (fun i => if i.val = 0 then r18 else if i.val = 1 then r0 else if i.val = 2 then r19 else paid)
def r21 : Rule 4 := row
  (fun i => if i.val = 0 then some (9/80) else if i.val = 2 then some (3/5) else none)
  (fun i => if i.val = 0 then r1 else if i.val = 2 then r2 else paid)
def r22 : Rule 4 := row
  (fun i => if i.val = 0 then some (0/1) else none)
  (fun i => if i.val = 0 then r0 else paid)
def r23 : Rule 4 := row
  (fun i => if i.val = 0 then some (117/160) else if i.val = 2 then some (1/80) else none)
  (fun i => if i.val = 0 then r22 else if i.val = 2 then r2 else paid)
def r24 : Rule 4 := row
  (fun i => if i.val = 0 then some (61/160) else if i.val = 1 then some (41/240) else if i.val = 2 then some (89/120) else none)
  (fun i => if i.val = 0 then r20 else if i.val = 1 then r21 else if i.val = 2 then r23 else paid)
def r25 : Rule 4 := row
  (fun i => if i.val = 2 then some (13/160) else none)
  (fun i => if i.val = 2 then r0 else paid)
def r26 : Rule 4 := row
  (fun i => if i.val = 1 then some (0/1) else if i.val = 2 then some (133/640) else none)
  (fun i => if i.val = 1 then r25 else if i.val = 2 then r2 else paid)
def r27 : Rule 4 := row
  (fun i => if i.val = 0 then some (57/80) else if i.val = 1 then some (13/160) else none)
  (fun i => if i.val = 0 then r0 else if i.val = 1 then r0 else paid)
def r28 : Rule 4 := row
  (fun i => if i.val = 0 then some (117/160) else if i.val = 1 then some (133/320) else if i.val = 2 then some (0/1) else none)
  (fun i => if i.val = 0 then r22 else if i.val = 1 then r9 else if i.val = 2 then r27 else paid)
def r29 : Rule 4 := row
  (fun i => if i.val = 0 then some (117/160) else if i.val = 1 then some (133/320) else if i.val = 2 then some (0/1) else none)
  (fun i => if i.val = 0 then r22 else if i.val = 1 then r26 else if i.val = 2 then r28 else paid)
def r30 : Rule 4 := row
  (fun i => if i.val = 0 then some (121/320) else if i.val = 1 then some (1/160) else if i.val = 2 then some (3/4) else none)
  (fun i => if i.val = 0 then r17 else if i.val = 1 then r24 else if i.val = 2 then r29 else paid)
def r31 : Rule 4 := row
  (fun i => if i.val = 0 then some (23/160) else if i.val = 1 then some (227/480) else none)
  (fun i => if i.val = 0 then r12 else if i.val = 1 then r30 else paid)
def r32 : Rule 4 := row
  (fun i => if i.val = 0 then some (21/80) else none)
  (fun i => if i.val = 0 then r31 else paid)

def rule := r32
def g : Q := 1193/1920

end Simes.K4
