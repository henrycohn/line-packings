module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box30.Bounds

/-! # Gram checks for row 19941 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_30_gram542_run : box19941_30_gram506_right.bind (run row19941Orientation.signs 0 0x0) = box19941_30_gram506_right :=
  run_from_zero row19941Orientation.signs 0 box19941_30_gram506_right

private def box19941_30_gram542_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram506_right 0 0 3 11 (-79782455042693) false).map Grid.toRows)
private def box19941_30_gram542_left : Option (Grid 12) := box19941_30_gram542_leftRows.map Grid.ofRows
private theorem box19941_30_gram542_left_eq : splitChild? row19941Orientation.signs box19941_30_gram506_right 0 0 3 11 (-79782455042693) false = box19941_30_gram542_left := by decide +kernel

private def box19941_30_gram542_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram506_right 0 0 3 11 (-79782455042693) true).map Grid.toRows)
private def box19941_30_gram542_right : Option (Grid 12) := box19941_30_gram542_rightRows.map Grid.ofRows
private theorem box19941_30_gram542_right_eq : splitChild? row19941Orientation.signs box19941_30_gram506_right 0 0 3 11 (-79782455042693) true = box19941_30_gram542_right := by decide +kernel

private def box19941_30_gram543_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram542_left.bind (run row19941Orientation.signs 5 0xb73174ba81b3b153b731))).map Grid.toRows)
private def box19941_30_gram543_run0 : Option (Grid 12) := box19941_30_gram543_run0Rows.map Grid.ofRows
private theorem box19941_30_gram543_run0_eq : (box19941_30_gram542_left.bind (run row19941Orientation.signs 5 0xb73174ba81b3b153b731)) = box19941_30_gram543_run0 := by decide +kernel

private theorem box19941_30_gram543_run : box19941_30_gram542_left.bind (run row19941Orientation.signs 5 0xb73174ba81b3b153b731) = box19941_30_gram543_run0 :=
  box19941_30_gram543_run0_eq

private def box19941_30_gram543_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram543_run0 0 0 4 11 (164604697760379) false).map Grid.toRows)
private def box19941_30_gram543_left : Option (Grid 12) := box19941_30_gram543_leftRows.map Grid.ofRows
private theorem box19941_30_gram543_left_eq : splitChild? row19941Orientation.signs box19941_30_gram543_run0 0 0 4 11 (164604697760379) false = box19941_30_gram543_left := by decide +kernel

private def box19941_30_gram543_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram543_run0 0 0 4 11 (164604697760379) true).map Grid.toRows)
private def box19941_30_gram543_right : Option (Grid 12) := box19941_30_gram543_rightRows.map Grid.ofRows
private theorem box19941_30_gram543_right_eq : splitChild? row19941Orientation.signs box19941_30_gram543_run0 0 0 4 11 (164604697760379) true = box19941_30_gram543_right := by decide +kernel

private def box19941_30_gram544_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram543_left.bind (run row19941Orientation.signs 7 0x84718794847184b98794b97474ba))).map Grid.toRows)
private def box19941_30_gram544_run0 : Option (Grid 12) := box19941_30_gram544_run0Rows.map Grid.ofRows
private theorem box19941_30_gram544_run0_eq : (box19941_30_gram543_left.bind (run row19941Orientation.signs 7 0x84718794847184b98794b97474ba)) = box19941_30_gram544_run0 := by decide +kernel

private theorem box19941_30_gram544_run : box19941_30_gram543_left.bind (run row19941Orientation.signs 7 0x84718794847184b98794b97474ba) = box19941_30_gram544_run0 :=
  box19941_30_gram544_run0_eq

private def box19941_30_gram544_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram544_run0 0 0 1 11 (150512133464290) false).map Grid.toRows)
private def box19941_30_gram544_left : Option (Grid 12) := box19941_30_gram544_leftRows.map Grid.ofRows
private theorem box19941_30_gram544_left_eq : splitChild? row19941Orientation.signs box19941_30_gram544_run0 0 0 1 11 (150512133464290) false = box19941_30_gram544_left := by decide +kernel

private def box19941_30_gram544_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram544_run0 0 0 1 11 (150512133464290) true).map Grid.toRows)
private def box19941_30_gram544_right : Option (Grid 12) := box19941_30_gram544_rightRows.map Grid.ofRows
private theorem box19941_30_gram544_right_eq : splitChild? row19941Orientation.signs box19941_30_gram544_run0 0 0 1 11 (150512133464290) true = box19941_30_gram544_right := by decide +kernel

private def box19941_30_gram545_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram544_left.bind (run row19941Orientation.signs 32 0x90626052604242314031502121304310321040974296219670946184917490749062615260526532869163914391648160819261973192314031502184b02130321093b821966184917461526532869184914391648163819371b3419231403184b081b997b46184917461838073615265328691849163914391b981648170814081847193718741973184b081b993b891b886a764a7a8948794b974a974a674917461838073708184718741b03184b074ba64b997b49184b97481b365b243b1b671b351b251b051b731b031))).map Grid.toRows)
private def box19941_30_gram545_run0 : Option (Grid 12) := box19941_30_gram545_run0Rows.map Grid.ofRows
private theorem box19941_30_gram545_run0_eq : (box19941_30_gram544_left.bind (run row19941Orientation.signs 32 0x90626052604242314031502121304310321040974296219670946184917490749062615260526532869163914391648160819261973192314031502184b02130321093b821966184917461526532869184914391648163819371b3419231403184b081b997b46184917461838073615265328691849163914391b981648170814081847193718741973184b081b993b891b886a764a7a8948794b974a974a674917461838073708184718741b03184b074ba64b997b49184b97481b365b243b1b671b351b251b051b731b031)) = box19941_30_gram545_run0 := by decide +kernel

private def box19941_30_gram545_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram545_run0.bind (run row19941Orientation.signs 32 0x90626052604242314031502121304310321040974296219670946184917490749062615260526532869163914391648160819261973192314031502184b02130321093b821966184917461526532869184914391648163819371b3419231403184b081b997b46184917461838073615265328691849163914391b981648170814081847193718741973184b0))).map Grid.toRows)
private def box19941_30_gram545_run32 : Option (Grid 12) := box19941_30_gram545_run32Rows.map Grid.ofRows
private theorem box19941_30_gram545_run32_eq : (box19941_30_gram545_run0.bind (run row19941Orientation.signs 32 0x90626052604242314031502121304310321040974296219670946184917490749062615260526532869163914391648160819261973192314031502184b02130321093b821966184917461526532869184914391648163819371b3419231403184b081b997b46184917461838073615265328691849163914391b981648170814081847193718741973184b0)) = box19941_30_gram545_run32 := by decide +kernel

private def box19941_30_gram545_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram545_run32.bind (run row19941Orientation.signs 32 0x90626052604242314031502121304310321040974296219670946184917490749062615260526532869163914391648160819261973192314031502184b02130321093b82196618491746152))).map Grid.toRows)
private def box19941_30_gram545_run64 : Option (Grid 12) := box19941_30_gram545_run64Rows.map Grid.ofRows
private theorem box19941_30_gram545_run64_eq : (box19941_30_gram545_run32.bind (run row19941Orientation.signs 32 0x90626052604242314031502121304310321040974296219670946184917490749062615260526532869163914391648160819261973192314031502184b02130321093b82196618491746152)) = box19941_30_gram545_run64 := by decide +kernel

private def box19941_30_gram545_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram545_run64.bind (run row19941Orientation.signs 6 0x906260526042423140315021))).map Grid.toRows)
private def box19941_30_gram545_run96 : Option (Grid 12) := box19941_30_gram545_run96Rows.map Grid.ofRows
private theorem box19941_30_gram545_run96_eq : (box19941_30_gram545_run64.bind (run row19941Orientation.signs 6 0x906260526042423140315021)) = box19941_30_gram545_run96 := by decide +kernel

private theorem box19941_30_gram545_run : box19941_30_gram544_left.bind (run row19941Orientation.signs 102 0x90626052604242314031502121304310321040974296219670946184917490749062615260526532869163914391648160819261973192314031502184b02130321093b821966184917461526532869184914391648163819371b3419231403184b081b997b46184917461838073615265328691849163914391b981648170814081847193718741973184b081b993b891b886a764a7a8948794b974a974a674917461838073708184718741b03184b074ba64b997b49184b97481b365b243b1b671b351b251b051b731b031) = box19941_30_gram545_run96 :=
  run_from_eq row19941Orientation.signs 32 70 0x90626052604242314031502121304310321040974296219670946184917490749062615260526532869163914391648160819261973192314031502184b02130321093b821966184917461526532869184914391648163819371b3419231403184b081b997b46184917461838073615265328691849163914391b981648170814081847193718741973184b081b993b891b886a764a7a8948794b974a974a674917461838073708184718741b03184b074ba64b997b49184b97481b365b243b1b671b351b251b051b731b031 box19941_30_gram545_run0_eq (run_from_eq row19941Orientation.signs 32 38 0x90626052604242314031502121304310321040974296219670946184917490749062615260526532869163914391648160819261973192314031502184b02130321093b821966184917461526532869184914391648163819371b3419231403184b081b997b46184917461838073615265328691849163914391b981648170814081847193718741973184b0 box19941_30_gram545_run32_eq (run_from_eq row19941Orientation.signs 32 6 0x90626052604242314031502121304310321040974296219670946184917490749062615260526532869163914391648160819261973192314031502184b02130321093b82196618491746152 box19941_30_gram545_run64_eq (box19941_30_gram545_run96_eq)))

def box19941_30_gram545 : Tree 12 := .close 102 0x90626052604242314031502121304310321040974296219670946184917490749062615260526532869163914391648160819261973192314031502184b02130321093b821966184917461526532869184914391648163819371b3419231403184b081b997b46184917461838073615265328691849163914391b981648170814081847193718741973184b081b993b891b886a764a7a8948794b974a974a674917461838073708184718741b03184b074ba64b997b49184b97481b365b243b1b671b351b251b051b731b031
private theorem box19941_30_gram545_checked : box19941_30_gram545.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram544_left = true :=
  Tree.checkToFrom_close_eq box19941_30_gram545_run (by decide +kernel)

private def box19941_30_gram546_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram544_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_30_gram546_run0 : Option (Grid 12) := box19941_30_gram546_run0Rows.map Grid.ofRows
private theorem box19941_30_gram546_run0_eq : (box19941_30_gram544_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_30_gram546_run0 := by decide +kernel

private theorem box19941_30_gram546_run : box19941_30_gram544_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_30_gram546_run0 :=
  box19941_30_gram546_run0_eq

def box19941_30_gram546 : Tree 12 := .close 1 0xb031
private theorem box19941_30_gram546_checked : box19941_30_gram546.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram544_right = true :=
  Tree.checkToFrom_close_eq box19941_30_gram546_run (by decide +kernel)

def box19941_30_gram544 : Tree 12 := .split 7 0x84718794847184b98794b97474ba 1 11 (150512133464290) box19941_30_gram545 box19941_30_gram546
private theorem box19941_30_gram544_checked : box19941_30_gram544.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram543_left = true :=
  Tree.checkToFrom_split_eq box19941_30_gram544_run box19941_30_gram544_left_eq box19941_30_gram544_right_eq box19941_30_gram545_checked box19941_30_gram546_checked

private def box19941_30_gram547_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram543_right.bind (run row19941Orientation.signs 2 0xb794b974))).map Grid.toRows)
private def box19941_30_gram547_run0 : Option (Grid 12) := box19941_30_gram547_run0Rows.map Grid.ofRows
private theorem box19941_30_gram547_run0_eq : (box19941_30_gram543_right.bind (run row19941Orientation.signs 2 0xb794b974)) = box19941_30_gram547_run0 := by decide +kernel

private theorem box19941_30_gram547_run : box19941_30_gram543_right.bind (run row19941Orientation.signs 2 0xb794b974) = box19941_30_gram547_run0 :=
  box19941_30_gram547_run0_eq

def box19941_30_gram547 : Tree 12 := .close 2 0xb794b974
private theorem box19941_30_gram547_checked : box19941_30_gram547.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram543_right = true :=
  Tree.checkToFrom_close_eq box19941_30_gram547_run (by decide +kernel)

def box19941_30_gram543 : Tree 12 := .split 5 0xb73174ba81b3b153b731 4 11 (164604697760379) box19941_30_gram544 box19941_30_gram547
private theorem box19941_30_gram543_checked : box19941_30_gram543.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram542_left = true :=
  Tree.checkToFrom_split_eq box19941_30_gram543_run box19941_30_gram543_left_eq box19941_30_gram543_right_eq box19941_30_gram544_checked box19941_30_gram547_checked

private def box19941_30_gram548_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram542_right.bind (run row19941Orientation.signs 1 0xb083))).map Grid.toRows)
private def box19941_30_gram548_run0 : Option (Grid 12) := box19941_30_gram548_run0Rows.map Grid.ofRows
private theorem box19941_30_gram548_run0_eq : (box19941_30_gram542_right.bind (run row19941Orientation.signs 1 0xb083)) = box19941_30_gram548_run0 := by decide +kernel

private theorem box19941_30_gram548_run : box19941_30_gram542_right.bind (run row19941Orientation.signs 1 0xb083) = box19941_30_gram548_run0 :=
  box19941_30_gram548_run0_eq

private def box19941_30_gram548_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram548_run0 0 0 1 11 (164604697760379) false).map Grid.toRows)
private def box19941_30_gram548_left : Option (Grid 12) := box19941_30_gram548_leftRows.map Grid.ofRows
private theorem box19941_30_gram548_left_eq : splitChild? row19941Orientation.signs box19941_30_gram548_run0 0 0 1 11 (164604697760379) false = box19941_30_gram548_left := by decide +kernel

private def box19941_30_gram548_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram548_run0 0 0 1 11 (164604697760379) true).map Grid.toRows)
private def box19941_30_gram548_right : Option (Grid 12) := box19941_30_gram548_rightRows.map Grid.ofRows
private theorem box19941_30_gram548_right_eq : splitChild? row19941Orientation.signs box19941_30_gram548_run0 0 0 1 11 (164604697760379) true = box19941_30_gram548_right := by decide +kernel

private def box19941_30_gram549_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram548_left.bind (run row19941Orientation.signs 1 0xb051))).map Grid.toRows)
private def box19941_30_gram549_run0 : Option (Grid 12) := box19941_30_gram549_run0Rows.map Grid.ofRows
private theorem box19941_30_gram549_run0_eq : (box19941_30_gram548_left.bind (run row19941Orientation.signs 1 0xb051)) = box19941_30_gram549_run0 := by decide +kernel

private theorem box19941_30_gram549_run : box19941_30_gram548_left.bind (run row19941Orientation.signs 1 0xb051) = box19941_30_gram549_run0 :=
  box19941_30_gram549_run0_eq

private def box19941_30_gram549_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram549_run0 0 0 4 11 (164604697760379) false).map Grid.toRows)
private def box19941_30_gram549_left : Option (Grid 12) := box19941_30_gram549_leftRows.map Grid.ofRows
private theorem box19941_30_gram549_left_eq : splitChild? row19941Orientation.signs box19941_30_gram549_run0 0 0 4 11 (164604697760379) false = box19941_30_gram549_left := by decide +kernel

private def box19941_30_gram549_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram549_run0 0 0 4 11 (164604697760379) true).map Grid.toRows)
private def box19941_30_gram549_right : Option (Grid 12) := box19941_30_gram549_rightRows.map Grid.ofRows
private theorem box19941_30_gram549_right_eq : splitChild? row19941Orientation.signs box19941_30_gram549_run0 0 0 4 11 (164604697760379) true = box19941_30_gram549_right := by decide +kernel

private theorem box19941_30_gram550_run : box19941_30_gram549_left.bind (run row19941Orientation.signs 0 0x0) = box19941_30_gram549_left :=
  run_from_zero row19941Orientation.signs 0 box19941_30_gram549_left

private def box19941_30_gram550_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram549_left 0 0 3 11 (-54829413498148) false).map Grid.toRows)
private def box19941_30_gram550_left : Option (Grid 12) := box19941_30_gram550_leftRows.map Grid.ofRows
private theorem box19941_30_gram550_left_eq : splitChild? row19941Orientation.signs box19941_30_gram549_left 0 0 3 11 (-54829413498148) false = box19941_30_gram550_left := by decide +kernel

private def box19941_30_gram550_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram549_left 0 0 3 11 (-54829413498148) true).map Grid.toRows)
private def box19941_30_gram550_right : Option (Grid 12) := box19941_30_gram550_rightRows.map Grid.ofRows
private theorem box19941_30_gram550_right_eq : splitChild? row19941Orientation.signs box19941_30_gram549_left 0 0 3 11 (-54829413498148) true = box19941_30_gram550_right := by decide +kernel

private def box19941_30_gram551_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram550_left.bind (run row19941Orientation.signs 2 0x708181b3))).map Grid.toRows)
private def box19941_30_gram551_run0 : Option (Grid 12) := box19941_30_gram551_run0Rows.map Grid.ofRows
private theorem box19941_30_gram551_run0_eq : (box19941_30_gram550_left.bind (run row19941Orientation.signs 2 0x708181b3)) = box19941_30_gram551_run0 := by decide +kernel

private theorem box19941_30_gram551_run : box19941_30_gram550_left.bind (run row19941Orientation.signs 2 0x708181b3) = box19941_30_gram551_run0 :=
  box19941_30_gram551_run0_eq

private def box19941_30_gram551_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram551_run0 0 0 1 11 (142149976792583) false).map Grid.toRows)
private def box19941_30_gram551_left : Option (Grid 12) := box19941_30_gram551_leftRows.map Grid.ofRows
private theorem box19941_30_gram551_left_eq : splitChild? row19941Orientation.signs box19941_30_gram551_run0 0 0 1 11 (142149976792583) false = box19941_30_gram551_left := by decide +kernel

private def box19941_30_gram551_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram551_run0 0 0 1 11 (142149976792583) true).map Grid.toRows)
private def box19941_30_gram551_right : Option (Grid 12) := box19941_30_gram551_rightRows.map Grid.ofRows
private theorem box19941_30_gram551_right_eq : splitChild? row19941Orientation.signs box19941_30_gram551_run0 0 0 1 11 (142149976792583) true = box19941_30_gram551_right := by decide +kernel

private def box19941_30_gram552_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram551_left.bind (run row19941Orientation.signs 19 0x71949173973193b8b97491749783b74174ba93b8b97487b3b74174bab74174bab730b051b731))).map Grid.toRows)
private def box19941_30_gram552_run0 : Option (Grid 12) := box19941_30_gram552_run0Rows.map Grid.ofRows
private theorem box19941_30_gram552_run0_eq : (box19941_30_gram551_left.bind (run row19941Orientation.signs 19 0x71949173973193b8b97491749783b74174ba93b8b97487b3b74174bab74174bab730b051b731)) = box19941_30_gram552_run0 := by decide +kernel

private theorem box19941_30_gram552_run : box19941_30_gram551_left.bind (run row19941Orientation.signs 19 0x71949173973193b8b97491749783b74174ba93b8b97487b3b74174bab74174bab730b051b731) = box19941_30_gram552_run0 :=
  box19941_30_gram552_run0_eq

def box19941_30_gram552 : Tree 12 := .close 19 0x71949173973193b8b97491749783b74174ba93b8b97487b3b74174bab74174bab730b051b731
private theorem box19941_30_gram552_checked : box19941_30_gram552.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram551_left = true :=
  Tree.checkToFrom_close_eq box19941_30_gram552_run (by decide +kernel)

private def box19941_30_gram553_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram551_right.bind (run row19941Orientation.signs 12 0x91749173973193b8b97491749781873174ba91b381b3b731))).map Grid.toRows)
private def box19941_30_gram553_run0 : Option (Grid 12) := box19941_30_gram553_run0Rows.map Grid.ofRows
private theorem box19941_30_gram553_run0_eq : (box19941_30_gram551_right.bind (run row19941Orientation.signs 12 0x91749173973193b8b97491749781873174ba91b381b3b731)) = box19941_30_gram553_run0 := by decide +kernel

private theorem box19941_30_gram553_run : box19941_30_gram551_right.bind (run row19941Orientation.signs 12 0x91749173973193b8b97491749781873174ba91b381b3b731) = box19941_30_gram553_run0 :=
  box19941_30_gram553_run0_eq

def box19941_30_gram553 : Tree 12 := .close 12 0x91749173973193b8b97491749781873174ba91b381b3b731
private theorem box19941_30_gram553_checked : box19941_30_gram553.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram551_right = true :=
  Tree.checkToFrom_close_eq box19941_30_gram553_run (by decide +kernel)

def box19941_30_gram551 : Tree 12 := .split 2 0x708181b3 1 11 (142149976792583) box19941_30_gram552 box19941_30_gram553
private theorem box19941_30_gram551_checked : box19941_30_gram551.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram550_left = true :=
  Tree.checkToFrom_split_eq box19941_30_gram551_run box19941_30_gram551_left_eq box19941_30_gram551_right_eq box19941_30_gram552_checked box19941_30_gram553_checked

private def box19941_30_gram554_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram550_right.bind (run row19941Orientation.signs 14 0x86106183867363b260b2b67132b0b730708187b381b3b683b083b253))).map Grid.toRows)
private def box19941_30_gram554_run0 : Option (Grid 12) := box19941_30_gram554_run0Rows.map Grid.ofRows
private theorem box19941_30_gram554_run0_eq : (box19941_30_gram550_right.bind (run row19941Orientation.signs 14 0x86106183867363b260b2b67132b0b730708187b381b3b683b083b253)) = box19941_30_gram554_run0 := by decide +kernel

private theorem box19941_30_gram554_run : box19941_30_gram550_right.bind (run row19941Orientation.signs 14 0x86106183867363b260b2b67132b0b730708187b381b3b683b083b253) = box19941_30_gram554_run0 :=
  box19941_30_gram554_run0_eq

def box19941_30_gram554 : Tree 12 := .close 14 0x86106183867363b260b2b67132b0b730708187b381b3b683b083b253
private theorem box19941_30_gram554_checked : box19941_30_gram554.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram550_right = true :=
  Tree.checkToFrom_close_eq box19941_30_gram554_run (by decide +kernel)

def box19941_30_gram550 : Tree 12 := .split 0 0x0 3 11 (-54829413498148) box19941_30_gram551 box19941_30_gram554
private theorem box19941_30_gram550_checked : box19941_30_gram550.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram549_left = true :=
  Tree.checkToFrom_split_eq box19941_30_gram550_run box19941_30_gram550_left_eq box19941_30_gram550_right_eq box19941_30_gram551_checked box19941_30_gram554_checked

private def box19941_30_gram555_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram549_right.bind (run row19941Orientation.signs 3 0x309693b443b8))).map Grid.toRows)
private def box19941_30_gram555_run0 : Option (Grid 12) := box19941_30_gram555_run0Rows.map Grid.ofRows
private theorem box19941_30_gram555_run0_eq : (box19941_30_gram549_right.bind (run row19941Orientation.signs 3 0x309693b443b8)) = box19941_30_gram555_run0 := by decide +kernel

private theorem box19941_30_gram555_run : box19941_30_gram549_right.bind (run row19941Orientation.signs 3 0x309693b443b8) = box19941_30_gram555_run0 :=
  box19941_30_gram555_run0_eq

def box19941_30_gram555 : Tree 12 := .close 3 0x309693b443b8
private theorem box19941_30_gram555_checked : box19941_30_gram555.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram549_right = true :=
  Tree.checkToFrom_close_eq box19941_30_gram555_run (by decide +kernel)

def box19941_30_gram549 : Tree 12 := .split 1 0xb051 4 11 (164604697760379) box19941_30_gram550 box19941_30_gram555
private theorem box19941_30_gram549_checked : box19941_30_gram549.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram548_left = true :=
  Tree.checkToFrom_split_eq box19941_30_gram549_run box19941_30_gram549_left_eq box19941_30_gram549_right_eq box19941_30_gram550_checked box19941_30_gram555_checked

private def box19941_30_gram556_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram548_right.bind (run row19941Orientation.signs 1 0xb531))).map Grid.toRows)
private def box19941_30_gram556_run0 : Option (Grid 12) := box19941_30_gram556_run0Rows.map Grid.ofRows
private theorem box19941_30_gram556_run0_eq : (box19941_30_gram548_right.bind (run row19941Orientation.signs 1 0xb531)) = box19941_30_gram556_run0 := by decide +kernel

private theorem box19941_30_gram556_run : box19941_30_gram548_right.bind (run row19941Orientation.signs 1 0xb531) = box19941_30_gram556_run0 :=
  box19941_30_gram556_run0_eq

def box19941_30_gram556 : Tree 12 := .close 1 0xb531
private theorem box19941_30_gram556_checked : box19941_30_gram556.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram548_right = true :=
  Tree.checkToFrom_close_eq box19941_30_gram556_run (by decide +kernel)

def box19941_30_gram548 : Tree 12 := .split 1 0xb083 1 11 (164604697760379) box19941_30_gram549 box19941_30_gram556
private theorem box19941_30_gram548_checked : box19941_30_gram548.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram542_right = true :=
  Tree.checkToFrom_split_eq box19941_30_gram548_run box19941_30_gram548_left_eq box19941_30_gram548_right_eq box19941_30_gram549_checked box19941_30_gram556_checked

def box19941_30_gram542 : Tree 12 := .split 0 0x0 3 11 (-79782455042693) box19941_30_gram543 box19941_30_gram548
theorem box19941_30_gram542_checked : box19941_30_gram542.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram506_right = true :=
  Tree.checkToFrom_split_eq box19941_30_gram542_run box19941_30_gram542_left_eq box19941_30_gram542_right_eq box19941_30_gram543_checked box19941_30_gram548_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
