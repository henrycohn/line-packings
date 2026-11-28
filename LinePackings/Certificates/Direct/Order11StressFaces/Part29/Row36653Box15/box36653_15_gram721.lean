module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box15.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box15.Bounds

/-! # Gram checks for row 36653 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36653_15_gram721_run : box36653_15_gram673_right.bind (run row36653Orientation.signs 0 0x0) = box36653_15_gram673_right :=
  run_from_zero row36653Orientation.signs 0 box36653_15_gram673_right

private def box36653_15_gram721_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram673_right 0 0 0 5 (176538294099918) false).map Grid.toRows)
private def box36653_15_gram721_left : Option (Grid 11) := box36653_15_gram721_leftRows.map Grid.ofRows
private theorem box36653_15_gram721_left_eq : splitChild? row36653Orientation.signs box36653_15_gram673_right 0 0 0 5 (176538294099918) false = box36653_15_gram721_left := by decide +kernel

private def box36653_15_gram721_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram673_right 0 0 0 5 (176538294099918) true).map Grid.toRows)
private def box36653_15_gram721_right : Option (Grid 11) := box36653_15_gram721_rightRows.map Grid.ofRows
private theorem box36653_15_gram721_right_eq : splitChild? row36653Orientation.signs box36653_15_gram673_right 0 0 0 5 (176538294099918) true = box36653_15_gram721_right := by decide +kernel

private def box36653_15_gram722_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram721_left.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_15_gram722_run0 : Option (Grid 11) := box36653_15_gram722_run0Rows.map Grid.ofRows
private theorem box36653_15_gram722_run0_eq : (box36653_15_gram721_left.bind (run row36653Orientation.signs 1 0x2150)) = box36653_15_gram722_run0 := by decide +kernel

private theorem box36653_15_gram722_run : box36653_15_gram721_left.bind (run row36653Orientation.signs 1 0x2150) = box36653_15_gram722_run0 :=
  box36653_15_gram722_run0_eq

private def box36653_15_gram722_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram722_run0 0 0 0 8 (127423732327198) false).map Grid.toRows)
private def box36653_15_gram722_left : Option (Grid 11) := box36653_15_gram722_leftRows.map Grid.ofRows
private theorem box36653_15_gram722_left_eq : splitChild? row36653Orientation.signs box36653_15_gram722_run0 0 0 0 8 (127423732327198) false = box36653_15_gram722_left := by decide +kernel

private def box36653_15_gram722_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram722_run0 0 0 0 8 (127423732327198) true).map Grid.toRows)
private def box36653_15_gram722_right : Option (Grid 11) := box36653_15_gram722_rightRows.map Grid.ofRows
private theorem box36653_15_gram722_right_eq : splitChild? row36653Orientation.signs box36653_15_gram722_run0 0 0 0 8 (127423732327198) true = box36653_15_gram722_right := by decide +kernel

private def box36653_15_gram723_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram722_left.bind (run row36653Orientation.signs 6 0x54a15310a185438031808150))).map Grid.toRows)
private def box36653_15_gram723_run0 : Option (Grid 11) := box36653_15_gram723_run0Rows.map Grid.ofRows
private theorem box36653_15_gram723_run0_eq : (box36653_15_gram722_left.bind (run row36653Orientation.signs 6 0x54a15310a185438031808150)) = box36653_15_gram723_run0 := by decide +kernel

private theorem box36653_15_gram723_run : box36653_15_gram722_left.bind (run row36653Orientation.signs 6 0x54a15310a185438031808150) = box36653_15_gram723_run0 :=
  box36653_15_gram723_run0_eq

private def box36653_15_gram723_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram723_run0 0 0 5 8 (-29194608781758) false).map Grid.toRows)
private def box36653_15_gram723_left : Option (Grid 11) := box36653_15_gram723_leftRows.map Grid.ofRows
private theorem box36653_15_gram723_left_eq : splitChild? row36653Orientation.signs box36653_15_gram723_run0 0 0 5 8 (-29194608781758) false = box36653_15_gram723_left := by decide +kernel

private def box36653_15_gram723_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram723_run0 0 0 5 8 (-29194608781758) true).map Grid.toRows)
private def box36653_15_gram723_right : Option (Grid 11) := box36653_15_gram723_rightRows.map Grid.ofRows
private theorem box36653_15_gram723_right_eq : splitChild? row36653Orientation.signs box36653_15_gram723_run0 0 0 5 8 (-29194608781758) true = box36653_15_gram723_right := by decide +kernel

private def box36653_15_gram724_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram723_left.bind (run row36653Orientation.signs 1 0x4251))).map Grid.toRows)
private def box36653_15_gram724_run0 : Option (Grid 11) := box36653_15_gram724_run0Rows.map Grid.ofRows
private theorem box36653_15_gram724_run0_eq : (box36653_15_gram723_left.bind (run row36653Orientation.signs 1 0x4251)) = box36653_15_gram724_run0 := by decide +kernel

private theorem box36653_15_gram724_run : box36653_15_gram723_left.bind (run row36653Orientation.signs 1 0x4251) = box36653_15_gram724_run0 :=
  box36653_15_gram724_run0_eq

private def box36653_15_gram724_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram724_run0 0 0 0 5 (164259653656738) false).map Grid.toRows)
private def box36653_15_gram724_left : Option (Grid 11) := box36653_15_gram724_leftRows.map Grid.ofRows
private theorem box36653_15_gram724_left_eq : splitChild? row36653Orientation.signs box36653_15_gram724_run0 0 0 0 5 (164259653656738) false = box36653_15_gram724_left := by decide +kernel

private def box36653_15_gram724_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram724_run0 0 0 0 5 (164259653656738) true).map Grid.toRows)
private def box36653_15_gram724_right : Option (Grid 11) := box36653_15_gram724_rightRows.map Grid.ofRows
private theorem box36653_15_gram724_right_eq : splitChild? row36653Orientation.signs box36653_15_gram724_run0 0 0 0 5 (164259653656738) true = box36653_15_gram724_right := by decide +kernel

private def box36653_15_gram725_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram724_left.bind (run row36653Orientation.signs 8 0x4286645353a8a3404385a083a05254a1321053a8a385a285a185658240815380825081502150))).map Grid.toRows)
private def box36653_15_gram725_run0 : Option (Grid 11) := box36653_15_gram725_run0Rows.map Grid.ofRows
private theorem box36653_15_gram725_run0_eq : (box36653_15_gram724_left.bind (run row36653Orientation.signs 8 0x4286645353a8a3404385a083a05254a1321053a8a385a285a185658240815380825081502150)) = box36653_15_gram725_run0 := by decide +kernel

private def box36653_15_gram725_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram725_run0.bind (run row36653Orientation.signs 8 0x4286645353a8a3404385a083a05254a1321053a8a385))).map Grid.toRows)
private def box36653_15_gram725_run8 : Option (Grid 11) := box36653_15_gram725_run8Rows.map Grid.ofRows
private theorem box36653_15_gram725_run8_eq : (box36653_15_gram725_run0.bind (run row36653Orientation.signs 8 0x4286645353a8a3404385a083a05254a1321053a8a385)) = box36653_15_gram725_run8 := by decide +kernel

private def box36653_15_gram725_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram725_run8.bind (run row36653Orientation.signs 3 0x4286645353a8))).map Grid.toRows)
private def box36653_15_gram725_run16 : Option (Grid 11) := box36653_15_gram725_run16Rows.map Grid.ofRows
private theorem box36653_15_gram725_run16_eq : (box36653_15_gram725_run8.bind (run row36653Orientation.signs 3 0x4286645353a8)) = box36653_15_gram725_run16 := by decide +kernel

private theorem box36653_15_gram725_run : box36653_15_gram724_left.bind (run row36653Orientation.signs 19 0x4286645353a8a3404385a083a05254a1321053a8a385a285a185658240815380825081502150) = box36653_15_gram725_run16 :=
  run_from_eq row36653Orientation.signs 8 11 0x4286645353a8a3404385a083a05254a1321053a8a385a285a185658240815380825081502150 box36653_15_gram725_run0_eq (run_from_eq row36653Orientation.signs 8 3 0x4286645353a8a3404385a083a05254a1321053a8a385 box36653_15_gram725_run8_eq (box36653_15_gram725_run16_eq))

private def box36653_15_gram725_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram725_run16 0 0 0 8 (115145091884018) false).map Grid.toRows)
private def box36653_15_gram725_left : Option (Grid 11) := box36653_15_gram725_leftRows.map Grid.ofRows
private theorem box36653_15_gram725_left_eq : splitChild? row36653Orientation.signs box36653_15_gram725_run16 0 0 0 8 (115145091884018) false = box36653_15_gram725_left := by decide +kernel

private def box36653_15_gram725_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram725_run16 0 0 0 8 (115145091884018) true).map Grid.toRows)
private def box36653_15_gram725_right : Option (Grid 11) := box36653_15_gram725_rightRows.map Grid.ofRows
private theorem box36653_15_gram725_right_eq : splitChild? row36653Orientation.signs box36653_15_gram725_run16 0 0 0 8 (115145091884018) true = box36653_15_gram725_right := by decide +kernel

private def box36653_15_gram726_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram725_left.bind (run row36653Orientation.signs 8 0x4321324042866453658240514231548031808250))).map Grid.toRows)
private def box36653_15_gram726_run0 : Option (Grid 11) := box36653_15_gram726_run0Rows.map Grid.ofRows
private theorem box36653_15_gram726_run0_eq : (box36653_15_gram725_left.bind (run row36653Orientation.signs 8 0x4321324042866453658240514231548031808250)) = box36653_15_gram726_run0 := by decide +kernel

private def box36653_15_gram726_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram726_run0.bind (run row36653Orientation.signs 2 0x43213240))).map Grid.toRows)
private def box36653_15_gram726_run8 : Option (Grid 11) := box36653_15_gram726_run8Rows.map Grid.ofRows
private theorem box36653_15_gram726_run8_eq : (box36653_15_gram726_run0.bind (run row36653Orientation.signs 2 0x43213240)) = box36653_15_gram726_run8 := by decide +kernel

private theorem box36653_15_gram726_run : box36653_15_gram725_left.bind (run row36653Orientation.signs 10 0x4321324042866453658240514231548031808250) = box36653_15_gram726_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x4321324042866453658240514231548031808250 box36653_15_gram726_run0_eq (box36653_15_gram726_run8_eq)

def box36653_15_gram726 : Tree 11 := .close 10 0x4321324042866453658240514231548031808250
private theorem box36653_15_gram726_checked : box36653_15_gram726.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram725_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram726_run (by decide +kernel)

private def box36653_15_gram727_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram725_right.bind (run row36653Orientation.signs 8 0x4321312032104286645382538241324142315380438031808150))).map Grid.toRows)
private def box36653_15_gram727_run0 : Option (Grid 11) := box36653_15_gram727_run0Rows.map Grid.ofRows
private theorem box36653_15_gram727_run0_eq : (box36653_15_gram725_right.bind (run row36653Orientation.signs 8 0x4321312032104286645382538241324142315380438031808150)) = box36653_15_gram727_run0 := by decide +kernel

private def box36653_15_gram727_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram727_run0.bind (run row36653Orientation.signs 5 0x43213120321042866453))).map Grid.toRows)
private def box36653_15_gram727_run8 : Option (Grid 11) := box36653_15_gram727_run8Rows.map Grid.ofRows
private theorem box36653_15_gram727_run8_eq : (box36653_15_gram727_run0.bind (run row36653Orientation.signs 5 0x43213120321042866453)) = box36653_15_gram727_run8 := by decide +kernel

private theorem box36653_15_gram727_run : box36653_15_gram725_right.bind (run row36653Orientation.signs 13 0x4321312032104286645382538241324142315380438031808150) = box36653_15_gram727_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0x4321312032104286645382538241324142315380438031808150 box36653_15_gram727_run0_eq (box36653_15_gram727_run8_eq)

def box36653_15_gram727 : Tree 11 := .close 13 0x4321312032104286645382538241324142315380438031808150
private theorem box36653_15_gram727_checked : box36653_15_gram727.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram725_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram727_run (by decide +kernel)

def box36653_15_gram725 : Tree 11 := .split 19 0x4286645353a8a3404385a083a05254a1321053a8a385a285a185658240815380825081502150 0 8 (115145091884018) box36653_15_gram726 box36653_15_gram727
private theorem box36653_15_gram725_checked : box36653_15_gram725.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram724_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram725_run box36653_15_gram725_left_eq box36653_15_gram725_right_eq box36653_15_gram726_checked box36653_15_gram727_checked

private def box36653_15_gram728_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram724_right.bind (run row36653Orientation.signs 3 0x408181502150))).map Grid.toRows)
private def box36653_15_gram728_run0 : Option (Grid 11) := box36653_15_gram728_run0Rows.map Grid.ofRows
private theorem box36653_15_gram728_run0_eq : (box36653_15_gram724_right.bind (run row36653Orientation.signs 3 0x408181502150)) = box36653_15_gram728_run0 := by decide +kernel

private theorem box36653_15_gram728_run : box36653_15_gram724_right.bind (run row36653Orientation.signs 3 0x408181502150) = box36653_15_gram728_run0 :=
  box36653_15_gram728_run0_eq

private def box36653_15_gram728_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram728_run0 0 0 0 8 (115145091884018) false).map Grid.toRows)
private def box36653_15_gram728_left : Option (Grid 11) := box36653_15_gram728_leftRows.map Grid.ofRows
private theorem box36653_15_gram728_left_eq : splitChild? row36653Orientation.signs box36653_15_gram728_run0 0 0 0 8 (115145091884018) false = box36653_15_gram728_left := by decide +kernel

private def box36653_15_gram728_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram728_run0 0 0 0 8 (115145091884018) true).map Grid.toRows)
private def box36653_15_gram728_right : Option (Grid 11) := box36653_15_gram728_rightRows.map Grid.ofRows
private theorem box36653_15_gram728_right_eq : splitChild? row36653Orientation.signs box36653_15_gram728_run0 0 0 0 8 (115145091884018) true = box36653_15_gram728_right := by decide +kernel

private def box36653_15_gram729_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram728_left.bind (run row36653Orientation.signs 8 0x4321438032403210428664536582408153804380318082508150))).map Grid.toRows)
private def box36653_15_gram729_run0 : Option (Grid 11) := box36653_15_gram729_run0Rows.map Grid.ofRows
private theorem box36653_15_gram729_run0_eq : (box36653_15_gram728_left.bind (run row36653Orientation.signs 8 0x4321438032403210428664536582408153804380318082508150)) = box36653_15_gram729_run0 := by decide +kernel

private def box36653_15_gram729_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram729_run0.bind (run row36653Orientation.signs 5 0x43214380324032104286))).map Grid.toRows)
private def box36653_15_gram729_run8 : Option (Grid 11) := box36653_15_gram729_run8Rows.map Grid.ofRows
private theorem box36653_15_gram729_run8_eq : (box36653_15_gram729_run0.bind (run row36653Orientation.signs 5 0x43214380324032104286)) = box36653_15_gram729_run8 := by decide +kernel

private theorem box36653_15_gram729_run : box36653_15_gram728_left.bind (run row36653Orientation.signs 13 0x4321438032403210428664536582408153804380318082508150) = box36653_15_gram729_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0x4321438032403210428664536582408153804380318082508150 box36653_15_gram729_run0_eq (box36653_15_gram729_run8_eq)

def box36653_15_gram729 : Tree 11 := .close 13 0x4321438032403210428664536582408153804380318082508150
private theorem box36653_15_gram729_checked : box36653_15_gram729.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram728_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram729_run (by decide +kernel)

private def box36653_15_gram730_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram728_right.bind (run row36653Orientation.signs 8 0x85328241324142314321438032104286645365824081423153804380318082508150))).map Grid.toRows)
private def box36653_15_gram730_run0 : Option (Grid 11) := box36653_15_gram730_run0Rows.map Grid.ofRows
private theorem box36653_15_gram730_run0_eq : (box36653_15_gram728_right.bind (run row36653Orientation.signs 8 0x85328241324142314321438032104286645365824081423153804380318082508150)) = box36653_15_gram730_run0 := by decide +kernel

private def box36653_15_gram730_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram730_run0.bind (run row36653Orientation.signs 8 0x853282413241423143214380321042866453))).map Grid.toRows)
private def box36653_15_gram730_run8 : Option (Grid 11) := box36653_15_gram730_run8Rows.map Grid.ofRows
private theorem box36653_15_gram730_run8_eq : (box36653_15_gram730_run0.bind (run row36653Orientation.signs 8 0x853282413241423143214380321042866453)) = box36653_15_gram730_run8 := by decide +kernel

private def box36653_15_gram730_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram730_run8.bind (run row36653Orientation.signs 1 0x8532))).map Grid.toRows)
private def box36653_15_gram730_run16 : Option (Grid 11) := box36653_15_gram730_run16Rows.map Grid.ofRows
private theorem box36653_15_gram730_run16_eq : (box36653_15_gram730_run8.bind (run row36653Orientation.signs 1 0x8532)) = box36653_15_gram730_run16 := by decide +kernel

private theorem box36653_15_gram730_run : box36653_15_gram728_right.bind (run row36653Orientation.signs 17 0x85328241324142314321438032104286645365824081423153804380318082508150) = box36653_15_gram730_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0x85328241324142314321438032104286645365824081423153804380318082508150 box36653_15_gram730_run0_eq (run_from_eq row36653Orientation.signs 8 1 0x853282413241423143214380321042866453 box36653_15_gram730_run8_eq (box36653_15_gram730_run16_eq))

def box36653_15_gram730 : Tree 11 := .close 17 0x85328241324142314321438032104286645365824081423153804380318082508150
private theorem box36653_15_gram730_checked : box36653_15_gram730.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram728_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram730_run (by decide +kernel)

def box36653_15_gram728 : Tree 11 := .split 3 0x408181502150 0 8 (115145091884018) box36653_15_gram729 box36653_15_gram730
private theorem box36653_15_gram728_checked : box36653_15_gram728.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram724_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram728_run box36653_15_gram728_left_eq box36653_15_gram728_right_eq box36653_15_gram729_checked box36653_15_gram730_checked

def box36653_15_gram724 : Tree 11 := .split 1 0x4251 0 5 (164259653656738) box36653_15_gram725 box36653_15_gram728
private theorem box36653_15_gram724_checked : box36653_15_gram724.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram723_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram724_run box36653_15_gram724_left_eq box36653_15_gram724_right_eq box36653_15_gram725_checked box36653_15_gram728_checked

private def box36653_15_gram731_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram723_right.bind (run row36653Orientation.signs 8 0x8540542042634051324054204263643243804250324042864385648354a14251405154a84385a185538082508150))).map Grid.toRows)
private def box36653_15_gram731_run0 : Option (Grid 11) := box36653_15_gram731_run0Rows.map Grid.ofRows
private theorem box36653_15_gram731_run0_eq : (box36653_15_gram723_right.bind (run row36653Orientation.signs 8 0x8540542042634051324054204263643243804250324042864385648354a14251405154a84385a185538082508150)) = box36653_15_gram731_run0 := by decide +kernel

private def box36653_15_gram731_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram731_run0.bind (run row36653Orientation.signs 8 0x8540542042634051324054204263643243804250324042864385648354a1))).map Grid.toRows)
private def box36653_15_gram731_run8 : Option (Grid 11) := box36653_15_gram731_run8Rows.map Grid.ofRows
private theorem box36653_15_gram731_run8_eq : (box36653_15_gram731_run0.bind (run row36653Orientation.signs 8 0x8540542042634051324054204263643243804250324042864385648354a1)) = box36653_15_gram731_run8 := by decide +kernel

private def box36653_15_gram731_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram731_run8.bind (run row36653Orientation.signs 7 0x8540542042634051324054204263))).map Grid.toRows)
private def box36653_15_gram731_run16 : Option (Grid 11) := box36653_15_gram731_run16Rows.map Grid.ofRows
private theorem box36653_15_gram731_run16_eq : (box36653_15_gram731_run8.bind (run row36653Orientation.signs 7 0x8540542042634051324054204263)) = box36653_15_gram731_run16 := by decide +kernel

private theorem box36653_15_gram731_run : box36653_15_gram723_right.bind (run row36653Orientation.signs 23 0x8540542042634051324054204263643243804250324042864385648354a14251405154a84385a185538082508150) = box36653_15_gram731_run16 :=
  run_from_eq row36653Orientation.signs 8 15 0x8540542042634051324054204263643243804250324042864385648354a14251405154a84385a185538082508150 box36653_15_gram731_run0_eq (run_from_eq row36653Orientation.signs 8 7 0x8540542042634051324054204263643243804250324042864385648354a1 box36653_15_gram731_run8_eq (box36653_15_gram731_run16_eq))

def box36653_15_gram731 : Tree 11 := .close 23 0x8540542042634051324054204263643243804250324042864385648354a14251405154a84385a185538082508150
private theorem box36653_15_gram731_checked : box36653_15_gram731.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram723_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram731_run (by decide +kernel)

def box36653_15_gram723 : Tree 11 := .split 6 0x54a15310a185438031808150 5 8 (-29194608781758) box36653_15_gram724 box36653_15_gram731
private theorem box36653_15_gram723_checked : box36653_15_gram723.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram722_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram723_run box36653_15_gram723_left_eq box36653_15_gram723_right_eq box36653_15_gram724_checked box36653_15_gram731_checked

private def box36653_15_gram732_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram722_right.bind (run row36653Orientation.signs 5 0x53203210608340833180))).map Grid.toRows)
private def box36653_15_gram732_run0 : Option (Grid 11) := box36653_15_gram732_run0Rows.map Grid.ofRows
private theorem box36653_15_gram732_run0_eq : (box36653_15_gram722_right.bind (run row36653Orientation.signs 5 0x53203210608340833180)) = box36653_15_gram732_run0 := by decide +kernel

private theorem box36653_15_gram732_run : box36653_15_gram722_right.bind (run row36653Orientation.signs 5 0x53203210608340833180) = box36653_15_gram732_run0 :=
  box36653_15_gram732_run0_eq

private def box36653_15_gram732_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram732_run0 0 0 5 8 (-29194608781758) false).map Grid.toRows)
private def box36653_15_gram732_left : Option (Grid 11) := box36653_15_gram732_leftRows.map Grid.ofRows
private theorem box36653_15_gram732_left_eq : splitChild? row36653Orientation.signs box36653_15_gram732_run0 0 0 5 8 (-29194608781758) false = box36653_15_gram732_left := by decide +kernel

private def box36653_15_gram732_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram732_run0 0 0 5 8 (-29194608781758) true).map Grid.toRows)
private def box36653_15_gram732_right : Option (Grid 11) := box36653_15_gram732_rightRows.map Grid.ofRows
private theorem box36653_15_gram732_right_eq : splitChild? row36653Orientation.signs box36653_15_gram732_run0 0 0 5 8 (-29194608781758) true = box36653_15_gram732_right := by decide +kernel

private def box36653_15_gram733_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram732_left.bind (run row36653Orientation.signs 1 0x4380))).map Grid.toRows)
private def box36653_15_gram733_run0 : Option (Grid 11) := box36653_15_gram733_run0Rows.map Grid.ofRows
private theorem box36653_15_gram733_run0_eq : (box36653_15_gram732_left.bind (run row36653Orientation.signs 1 0x4380)) = box36653_15_gram733_run0 := by decide +kernel

private theorem box36653_15_gram733_run : box36653_15_gram732_left.bind (run row36653Orientation.signs 1 0x4380) = box36653_15_gram733_run0 :=
  box36653_15_gram733_run0_eq

private def box36653_15_gram733_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram733_run0 0 0 0 5 (164259653656738) false).map Grid.toRows)
private def box36653_15_gram733_left : Option (Grid 11) := box36653_15_gram733_leftRows.map Grid.ofRows
private theorem box36653_15_gram733_left_eq : splitChild? row36653Orientation.signs box36653_15_gram733_run0 0 0 0 5 (164259653656738) false = box36653_15_gram733_left := by decide +kernel

private def box36653_15_gram733_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram733_run0 0 0 0 5 (164259653656738) true).map Grid.toRows)
private def box36653_15_gram733_right : Option (Grid 11) := box36653_15_gram733_rightRows.map Grid.ofRows
private theorem box36653_15_gram733_right_eq : splitChild? row36653Orientation.signs box36653_15_gram733_run0 0 0 0 5 (164259653656738) true = box36653_15_gram733_right := by decide +kernel

private def box36653_15_gram734_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram733_left.bind (run row36653Orientation.signs 8 0x53a8a3404385a083421053a8a340a05254a1a285a1855380825081502150))).map Grid.toRows)
private def box36653_15_gram734_run0 : Option (Grid 11) := box36653_15_gram734_run0Rows.map Grid.ofRows
private theorem box36653_15_gram734_run0_eq : (box36653_15_gram733_left.bind (run row36653Orientation.signs 8 0x53a8a3404385a083421053a8a340a05254a1a285a1855380825081502150)) = box36653_15_gram734_run0 := by decide +kernel

private def box36653_15_gram734_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram734_run0.bind (run row36653Orientation.signs 7 0x53a8a3404385a083421053a8a340))).map Grid.toRows)
private def box36653_15_gram734_run8 : Option (Grid 11) := box36653_15_gram734_run8Rows.map Grid.ofRows
private theorem box36653_15_gram734_run8_eq : (box36653_15_gram734_run0.bind (run row36653Orientation.signs 7 0x53a8a3404385a083421053a8a340)) = box36653_15_gram734_run8 := by decide +kernel

private theorem box36653_15_gram734_run : box36653_15_gram733_left.bind (run row36653Orientation.signs 15 0x53a8a3404385a083421053a8a340a05254a1a285a1855380825081502150) = box36653_15_gram734_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0x53a8a3404385a083421053a8a340a05254a1a285a1855380825081502150 box36653_15_gram734_run0_eq (box36653_15_gram734_run8_eq)

private def box36653_15_gram734_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram734_run8 0 0 0 8 (139702372770378) false).map Grid.toRows)
private def box36653_15_gram734_left : Option (Grid 11) := box36653_15_gram734_leftRows.map Grid.ofRows
private theorem box36653_15_gram734_left_eq : splitChild? row36653Orientation.signs box36653_15_gram734_run8 0 0 0 8 (139702372770378) false = box36653_15_gram734_left := by decide +kernel

private def box36653_15_gram734_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram734_run8 0 0 0 8 (139702372770378) true).map Grid.toRows)
private def box36653_15_gram734_right : Option (Grid 11) := box36653_15_gram734_rightRows.map Grid.ofRows
private theorem box36653_15_gram734_right_eq : splitChild? row36653Orientation.signs box36653_15_gram734_run8 0 0 0 8 (139702372770378) true = box36653_15_gram734_right := by decide +kernel

private def box36653_15_gram735_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram734_left.bind (run row36653Orientation.signs 8 0xa152a142a24142314286a285a1856453658254314380318082508150))).map Grid.toRows)
private def box36653_15_gram735_run0 : Option (Grid 11) := box36653_15_gram735_run0Rows.map Grid.ofRows
private theorem box36653_15_gram735_run0_eq : (box36653_15_gram734_left.bind (run row36653Orientation.signs 8 0xa152a142a24142314286a285a1856453658254314380318082508150)) = box36653_15_gram735_run0 := by decide +kernel

private def box36653_15_gram735_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram735_run0.bind (run row36653Orientation.signs 6 0xa152a142a24142314286a285))).map Grid.toRows)
private def box36653_15_gram735_run8 : Option (Grid 11) := box36653_15_gram735_run8Rows.map Grid.ofRows
private theorem box36653_15_gram735_run8_eq : (box36653_15_gram735_run0.bind (run row36653Orientation.signs 6 0xa152a142a24142314286a285)) = box36653_15_gram735_run8 := by decide +kernel

private theorem box36653_15_gram735_run : box36653_15_gram734_left.bind (run row36653Orientation.signs 14 0xa152a142a24142314286a285a1856453658254314380318082508150) = box36653_15_gram735_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0xa152a142a24142314286a285a1856453658254314380318082508150 box36653_15_gram735_run0_eq (box36653_15_gram735_run8_eq)

def box36653_15_gram735 : Tree 11 := .close 14 0xa152a142a24142314286a285a1856453658254314380318082508150
private theorem box36653_15_gram735_checked : box36653_15_gram735.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram734_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram735_run (by decide +kernel)

private def box36653_15_gram736_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram734_right.bind (run row36653Orientation.signs 8 0x61536543614365823142824132414231432132603210428643856184608364536582543153804380318082508150))).map Grid.toRows)
private def box36653_15_gram736_run0 : Option (Grid 11) := box36653_15_gram736_run0Rows.map Grid.ofRows
private theorem box36653_15_gram736_run0_eq : (box36653_15_gram734_right.bind (run row36653Orientation.signs 8 0x61536543614365823142824132414231432132603210428643856184608364536582543153804380318082508150)) = box36653_15_gram736_run0 := by decide +kernel

private def box36653_15_gram736_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram736_run0.bind (run row36653Orientation.signs 8 0x615365436143658231428241324142314321326032104286438561846083))).map Grid.toRows)
private def box36653_15_gram736_run8 : Option (Grid 11) := box36653_15_gram736_run8Rows.map Grid.ofRows
private theorem box36653_15_gram736_run8_eq : (box36653_15_gram736_run0.bind (run row36653Orientation.signs 8 0x615365436143658231428241324142314321326032104286438561846083)) = box36653_15_gram736_run8 := by decide +kernel

private def box36653_15_gram736_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram736_run8.bind (run row36653Orientation.signs 7 0x6153654361436582314282413241))).map Grid.toRows)
private def box36653_15_gram736_run16 : Option (Grid 11) := box36653_15_gram736_run16Rows.map Grid.ofRows
private theorem box36653_15_gram736_run16_eq : (box36653_15_gram736_run8.bind (run row36653Orientation.signs 7 0x6153654361436582314282413241)) = box36653_15_gram736_run16 := by decide +kernel

private theorem box36653_15_gram736_run : box36653_15_gram734_right.bind (run row36653Orientation.signs 23 0x61536543614365823142824132414231432132603210428643856184608364536582543153804380318082508150) = box36653_15_gram736_run16 :=
  run_from_eq row36653Orientation.signs 8 15 0x61536543614365823142824132414231432132603210428643856184608364536582543153804380318082508150 box36653_15_gram736_run0_eq (run_from_eq row36653Orientation.signs 8 7 0x615365436143658231428241324142314321326032104286438561846083 box36653_15_gram736_run8_eq (box36653_15_gram736_run16_eq))

def box36653_15_gram736 : Tree 11 := .close 23 0x61536543614365823142824132414231432132603210428643856184608364536582543153804380318082508150
private theorem box36653_15_gram736_checked : box36653_15_gram736.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram734_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram736_run (by decide +kernel)

def box36653_15_gram734 : Tree 11 := .split 15 0x53a8a3404385a083421053a8a340a05254a1a285a1855380825081502150 0 8 (139702372770378) box36653_15_gram735 box36653_15_gram736
private theorem box36653_15_gram734_checked : box36653_15_gram734.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram733_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram734_run box36653_15_gram734_left_eq box36653_15_gram734_right_eq box36653_15_gram735_checked box36653_15_gram736_checked

private def box36653_15_gram737_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram733_right.bind (run row36653Orientation.signs 8 0x53a8a38461846483438042106120405181502150))).map Grid.toRows)
private def box36653_15_gram737_run0 : Option (Grid 11) := box36653_15_gram737_run0Rows.map Grid.ofRows
private theorem box36653_15_gram737_run0_eq : (box36653_15_gram733_right.bind (run row36653Orientation.signs 8 0x53a8a38461846483438042106120405181502150)) = box36653_15_gram737_run0 := by decide +kernel

private def box36653_15_gram737_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram737_run0.bind (run row36653Orientation.signs 2 0x53a8a384))).map Grid.toRows)
private def box36653_15_gram737_run8 : Option (Grid 11) := box36653_15_gram737_run8Rows.map Grid.ofRows
private theorem box36653_15_gram737_run8_eq : (box36653_15_gram737_run0.bind (run row36653Orientation.signs 2 0x53a8a384)) = box36653_15_gram737_run8 := by decide +kernel

private theorem box36653_15_gram737_run : box36653_15_gram733_right.bind (run row36653Orientation.signs 10 0x53a8a38461846483438042106120405181502150) = box36653_15_gram737_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x53a8a38461846483438042106120405181502150 box36653_15_gram737_run0_eq (box36653_15_gram737_run8_eq)

private def box36653_15_gram737_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram737_run8 0 0 0 8 (139702372770378) false).map Grid.toRows)
private def box36653_15_gram737_left : Option (Grid 11) := box36653_15_gram737_leftRows.map Grid.ofRows
private theorem box36653_15_gram737_left_eq : splitChild? row36653Orientation.signs box36653_15_gram737_run8 0 0 0 8 (139702372770378) false = box36653_15_gram737_left := by decide +kernel

private def box36653_15_gram737_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram737_run8 0 0 0 8 (139702372770378) true).map Grid.toRows)
private def box36653_15_gram737_right : Option (Grid 11) := box36653_15_gram737_rightRows.map Grid.ofRows
private theorem box36653_15_gram737_right_eq : splitChild? row36653Orientation.signs box36653_15_gram737_run8 0 0 0 8 (139702372770378) true = box36653_15_gram737_right := by decide +kernel

private def box36653_15_gram738_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram737_left.bind (run row36653Orientation.signs 8 0x108440838143432132104286408164314380318082508150))).map Grid.toRows)
private def box36653_15_gram738_run0 : Option (Grid 11) := box36653_15_gram738_run0Rows.map Grid.ofRows
private theorem box36653_15_gram738_run0_eq : (box36653_15_gram737_left.bind (run row36653Orientation.signs 8 0x108440838143432132104286408164314380318082508150)) = box36653_15_gram738_run0 := by decide +kernel

private def box36653_15_gram738_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram738_run0.bind (run row36653Orientation.signs 4 0x1084408381434321))).map Grid.toRows)
private def box36653_15_gram738_run8 : Option (Grid 11) := box36653_15_gram738_run8Rows.map Grid.ofRows
private theorem box36653_15_gram738_run8_eq : (box36653_15_gram738_run0.bind (run row36653Orientation.signs 4 0x1084408381434321)) = box36653_15_gram738_run8 := by decide +kernel

private theorem box36653_15_gram738_run : box36653_15_gram737_left.bind (run row36653Orientation.signs 12 0x108440838143432132104286408164314380318082508150) = box36653_15_gram738_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x108440838143432132104286408164314380318082508150 box36653_15_gram738_run0_eq (box36653_15_gram738_run8_eq)

def box36653_15_gram738 : Tree 11 := .close 12 0x108440838143432132104286408164314380318082508150
private theorem box36653_15_gram738_checked : box36653_15_gram738.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram737_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram738_run (by decide +kernel)

private def box36653_15_gram739_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram737_right.bind (run row36653Orientation.signs 8 0x80636052634131606520612065104385614360526531543153a84385a35461435431438053a8a38461844083658240516431543153804380318082508150))).map Grid.toRows)
private def box36653_15_gram739_run0 : Option (Grid 11) := box36653_15_gram739_run0Rows.map Grid.ofRows
private theorem box36653_15_gram739_run0_eq : (box36653_15_gram737_right.bind (run row36653Orientation.signs 8 0x80636052634131606520612065104385614360526531543153a84385a35461435431438053a8a38461844083658240516431543153804380318082508150)) = box36653_15_gram739_run0 := by decide +kernel

private def box36653_15_gram739_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram739_run0.bind (run row36653Orientation.signs 8 0x80636052634131606520612065104385614360526531543153a84385a35461435431438053a8a384618440836582))).map Grid.toRows)
private def box36653_15_gram739_run8 : Option (Grid 11) := box36653_15_gram739_run8Rows.map Grid.ofRows
private theorem box36653_15_gram739_run8_eq : (box36653_15_gram739_run0.bind (run row36653Orientation.signs 8 0x80636052634131606520612065104385614360526531543153a84385a35461435431438053a8a384618440836582)) = box36653_15_gram739_run8 := by decide +kernel

private def box36653_15_gram739_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram739_run8.bind (run row36653Orientation.signs 8 0x80636052634131606520612065104385614360526531543153a84385a354))).map Grid.toRows)
private def box36653_15_gram739_run16 : Option (Grid 11) := box36653_15_gram739_run16Rows.map Grid.ofRows
private theorem box36653_15_gram739_run16_eq : (box36653_15_gram739_run8.bind (run row36653Orientation.signs 8 0x80636052634131606520612065104385614360526531543153a84385a354)) = box36653_15_gram739_run16 := by decide +kernel

private def box36653_15_gram739_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram739_run16.bind (run row36653Orientation.signs 7 0x8063605263413160652061206510))).map Grid.toRows)
private def box36653_15_gram739_run24 : Option (Grid 11) := box36653_15_gram739_run24Rows.map Grid.ofRows
private theorem box36653_15_gram739_run24_eq : (box36653_15_gram739_run16.bind (run row36653Orientation.signs 7 0x8063605263413160652061206510)) = box36653_15_gram739_run24 := by decide +kernel

private theorem box36653_15_gram739_run : box36653_15_gram737_right.bind (run row36653Orientation.signs 31 0x80636052634131606520612065104385614360526531543153a84385a35461435431438053a8a38461844083658240516431543153804380318082508150) = box36653_15_gram739_run24 :=
  run_from_eq row36653Orientation.signs 8 23 0x80636052634131606520612065104385614360526531543153a84385a35461435431438053a8a38461844083658240516431543153804380318082508150 box36653_15_gram739_run0_eq (run_from_eq row36653Orientation.signs 8 15 0x80636052634131606520612065104385614360526531543153a84385a35461435431438053a8a384618440836582 box36653_15_gram739_run8_eq (run_from_eq row36653Orientation.signs 8 7 0x80636052634131606520612065104385614360526531543153a84385a354 box36653_15_gram739_run16_eq (box36653_15_gram739_run24_eq)))

def box36653_15_gram739 : Tree 11 := .close 31 0x80636052634131606520612065104385614360526531543153a84385a35461435431438053a8a38461844083658240516431543153804380318082508150
private theorem box36653_15_gram739_checked : box36653_15_gram739.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram737_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram739_run (by decide +kernel)

def box36653_15_gram737 : Tree 11 := .split 10 0x53a8a38461846483438042106120405181502150 0 8 (139702372770378) box36653_15_gram738 box36653_15_gram739
private theorem box36653_15_gram737_checked : box36653_15_gram737.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram733_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram737_run box36653_15_gram737_left_eq box36653_15_gram737_right_eq box36653_15_gram738_checked box36653_15_gram739_checked

def box36653_15_gram733 : Tree 11 := .split 1 0x4380 0 5 (164259653656738) box36653_15_gram734 box36653_15_gram737
private theorem box36653_15_gram733_checked : box36653_15_gram733.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram732_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram733_run box36653_15_gram733_left_eq box36653_15_gram733_right_eq box36653_15_gram734_checked box36653_15_gram737_checked

private def box36653_15_gram740_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram732_right.bind (run row36653Orientation.signs 8 0x6052652065436043438053405410405154a85380))).map Grid.toRows)
private def box36653_15_gram740_run0 : Option (Grid 11) := box36653_15_gram740_run0Rows.map Grid.ofRows
private theorem box36653_15_gram740_run0_eq : (box36653_15_gram732_right.bind (run row36653Orientation.signs 8 0x6052652065436043438053405410405154a85380)) = box36653_15_gram740_run0 := by decide +kernel

private def box36653_15_gram740_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram740_run0.bind (run row36653Orientation.signs 2 0x60526520))).map Grid.toRows)
private def box36653_15_gram740_run8 : Option (Grid 11) := box36653_15_gram740_run8Rows.map Grid.ofRows
private theorem box36653_15_gram740_run8_eq : (box36653_15_gram740_run0.bind (run row36653Orientation.signs 2 0x60526520)) = box36653_15_gram740_run8 := by decide +kernel

private theorem box36653_15_gram740_run : box36653_15_gram732_right.bind (run row36653Orientation.signs 10 0x6052652065436043438053405410405154a85380) = box36653_15_gram740_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x6052652065436043438053405410405154a85380 box36653_15_gram740_run0_eq (box36653_15_gram740_run8_eq)

def box36653_15_gram740 : Tree 11 := .close 10 0x6052652065436043438053405410405154a85380
private theorem box36653_15_gram740_checked : box36653_15_gram740.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram732_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram740_run (by decide +kernel)

def box36653_15_gram732 : Tree 11 := .split 5 0x53203210608340833180 5 8 (-29194608781758) box36653_15_gram733 box36653_15_gram740
private theorem box36653_15_gram732_checked : box36653_15_gram732.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram722_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram732_run box36653_15_gram732_left_eq box36653_15_gram732_right_eq box36653_15_gram733_checked box36653_15_gram740_checked

def box36653_15_gram722 : Tree 11 := .split 1 0x2150 0 8 (127423732327198) box36653_15_gram723 box36653_15_gram732
private theorem box36653_15_gram722_checked : box36653_15_gram722.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram721_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram722_run box36653_15_gram722_left_eq box36653_15_gram722_right_eq box36653_15_gram723_checked box36653_15_gram732_checked

private def box36653_15_gram741_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram721_right.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_15_gram741_run0 : Option (Grid 11) := box36653_15_gram741_run0Rows.map Grid.ofRows
private theorem box36653_15_gram741_run0_eq : (box36653_15_gram721_right.bind (run row36653Orientation.signs 1 0x2150)) = box36653_15_gram741_run0 := by decide +kernel

private theorem box36653_15_gram741_run : box36653_15_gram721_right.bind (run row36653Orientation.signs 1 0x2150) = box36653_15_gram741_run0 :=
  box36653_15_gram741_run0_eq

private def box36653_15_gram741_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram741_run0 0 0 0 8 (127423732327198) false).map Grid.toRows)
private def box36653_15_gram741_left : Option (Grid 11) := box36653_15_gram741_leftRows.map Grid.ofRows
private theorem box36653_15_gram741_left_eq : splitChild? row36653Orientation.signs box36653_15_gram741_run0 0 0 0 8 (127423732327198) false = box36653_15_gram741_left := by decide +kernel

private def box36653_15_gram741_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram741_run0 0 0 0 8 (127423732327198) true).map Grid.toRows)
private def box36653_15_gram741_right : Option (Grid 11) := box36653_15_gram741_rightRows.map Grid.ofRows
private theorem box36653_15_gram741_right_eq : splitChild? row36653Orientation.signs box36653_15_gram741_run0 0 0 0 8 (127423732327198) true = box36653_15_gram741_right := by decide +kernel

private def box36653_15_gram742_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram741_left.bind (run row36653Orientation.signs 3 0x531031808150))).map Grid.toRows)
private def box36653_15_gram742_run0 : Option (Grid 11) := box36653_15_gram742_run0Rows.map Grid.ofRows
private theorem box36653_15_gram742_run0_eq : (box36653_15_gram741_left.bind (run row36653Orientation.signs 3 0x531031808150)) = box36653_15_gram742_run0 := by decide +kernel

private theorem box36653_15_gram742_run : box36653_15_gram741_left.bind (run row36653Orientation.signs 3 0x531031808150) = box36653_15_gram742_run0 :=
  box36653_15_gram742_run0_eq

private def box36653_15_gram742_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram742_run0 0 0 5 8 (-29194608781758) false).map Grid.toRows)
private def box36653_15_gram742_left : Option (Grid 11) := box36653_15_gram742_leftRows.map Grid.ofRows
private theorem box36653_15_gram742_left_eq : splitChild? row36653Orientation.signs box36653_15_gram742_run0 0 0 5 8 (-29194608781758) false = box36653_15_gram742_left := by decide +kernel

private def box36653_15_gram742_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram742_run0 0 0 5 8 (-29194608781758) true).map Grid.toRows)
private def box36653_15_gram742_right : Option (Grid 11) := box36653_15_gram742_rightRows.map Grid.ofRows
private theorem box36653_15_gram742_right_eq : splitChild? row36653Orientation.signs box36653_15_gram742_run0 0 0 5 8 (-29194608781758) true = box36653_15_gram742_right := by decide +kernel

private theorem box36653_15_gram743_run : box36653_15_gram742_left.bind (run row36653Orientation.signs 0 0x0) = box36653_15_gram742_left :=
  run_from_zero row36653Orientation.signs 0 box36653_15_gram742_left

private def box36653_15_gram743_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram742_left 0 0 0 5 (188816934543098) false).map Grid.toRows)
private def box36653_15_gram743_left : Option (Grid 11) := box36653_15_gram743_leftRows.map Grid.ofRows
private theorem box36653_15_gram743_left_eq : splitChild? row36653Orientation.signs box36653_15_gram742_left 0 0 0 5 (188816934543098) false = box36653_15_gram743_left := by decide +kernel

private def box36653_15_gram743_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram742_left 0 0 0 5 (188816934543098) true).map Grid.toRows)
private def box36653_15_gram743_right : Option (Grid 11) := box36653_15_gram743_rightRows.map Grid.ofRows
private theorem box36653_15_gram743_right_eq : splitChild? row36653Orientation.signs box36653_15_gram742_left 0 0 0 5 (188816934543098) true = box36653_15_gram743_right := by decide +kernel

private def box36653_15_gram744_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram743_left.bind (run row36653Orientation.signs 2 0x42512150))).map Grid.toRows)
private def box36653_15_gram744_run0 : Option (Grid 11) := box36653_15_gram744_run0Rows.map Grid.ofRows
private theorem box36653_15_gram744_run0_eq : (box36653_15_gram743_left.bind (run row36653Orientation.signs 2 0x42512150)) = box36653_15_gram744_run0 := by decide +kernel

private theorem box36653_15_gram744_run : box36653_15_gram743_left.bind (run row36653Orientation.signs 2 0x42512150) = box36653_15_gram744_run0 :=
  box36653_15_gram744_run0_eq

private def box36653_15_gram744_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram744_run0 0 0 0 8 (115145091884018) false).map Grid.toRows)
private def box36653_15_gram744_left : Option (Grid 11) := box36653_15_gram744_leftRows.map Grid.ofRows
private theorem box36653_15_gram744_left_eq : splitChild? row36653Orientation.signs box36653_15_gram744_run0 0 0 0 8 (115145091884018) false = box36653_15_gram744_left := by decide +kernel

private def box36653_15_gram744_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram744_run0 0 0 0 8 (115145091884018) true).map Grid.toRows)
private def box36653_15_gram744_right : Option (Grid 11) := box36653_15_gram744_rightRows.map Grid.ofRows
private theorem box36653_15_gram744_right_eq : splitChild? row36653Orientation.signs box36653_15_gram744_run0 0 0 0 8 (115145091884018) true = box36653_15_gram744_right := by decide +kernel

private def box36653_15_gram745_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram744_left.bind (run row36653Orientation.signs 8 0x21a521a4a142a2414286a285a18564536582423153804380318082508150))).map Grid.toRows)
private def box36653_15_gram745_run0 : Option (Grid 11) := box36653_15_gram745_run0Rows.map Grid.ofRows
private theorem box36653_15_gram745_run0_eq : (box36653_15_gram744_left.bind (run row36653Orientation.signs 8 0x21a521a4a142a2414286a285a18564536582423153804380318082508150)) = box36653_15_gram745_run0 := by decide +kernel

private def box36653_15_gram745_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram745_run0.bind (run row36653Orientation.signs 7 0x21a521a4a142a2414286a285a185))).map Grid.toRows)
private def box36653_15_gram745_run8 : Option (Grid 11) := box36653_15_gram745_run8Rows.map Grid.ofRows
private theorem box36653_15_gram745_run8_eq : (box36653_15_gram745_run0.bind (run row36653Orientation.signs 7 0x21a521a4a142a2414286a285a185)) = box36653_15_gram745_run8 := by decide +kernel

private theorem box36653_15_gram745_run : box36653_15_gram744_left.bind (run row36653Orientation.signs 15 0x21a521a4a142a2414286a285a18564536582423153804380318082508150) = box36653_15_gram745_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0x21a521a4a142a2414286a285a18564536582423153804380318082508150 box36653_15_gram745_run0_eq (box36653_15_gram745_run8_eq)

def box36653_15_gram745 : Tree 11 := .close 15 0x21a521a4a142a2414286a285a18564536582423153804380318082508150
private theorem box36653_15_gram745_checked : box36653_15_gram745.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram744_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram745_run (by decide +kernel)

private def box36653_15_gram746_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram744_right.bind (run row36653Orientation.signs 8 0x3241432132404286328564536582824142314380428664536582408153804380318082508150))).map Grid.toRows)
private def box36653_15_gram746_run0 : Option (Grid 11) := box36653_15_gram746_run0Rows.map Grid.ofRows
private theorem box36653_15_gram746_run0_eq : (box36653_15_gram744_right.bind (run row36653Orientation.signs 8 0x3241432132404286328564536582824142314380428664536582408153804380318082508150)) = box36653_15_gram746_run0 := by decide +kernel

private def box36653_15_gram746_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram746_run0.bind (run row36653Orientation.signs 8 0x32414321324042863285645365828241423143804286))).map Grid.toRows)
private def box36653_15_gram746_run8 : Option (Grid 11) := box36653_15_gram746_run8Rows.map Grid.ofRows
private theorem box36653_15_gram746_run8_eq : (box36653_15_gram746_run0.bind (run row36653Orientation.signs 8 0x32414321324042863285645365828241423143804286)) = box36653_15_gram746_run8 := by decide +kernel

private def box36653_15_gram746_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram746_run8.bind (run row36653Orientation.signs 3 0x324143213240))).map Grid.toRows)
private def box36653_15_gram746_run16 : Option (Grid 11) := box36653_15_gram746_run16Rows.map Grid.ofRows
private theorem box36653_15_gram746_run16_eq : (box36653_15_gram746_run8.bind (run row36653Orientation.signs 3 0x324143213240)) = box36653_15_gram746_run16 := by decide +kernel

private theorem box36653_15_gram746_run : box36653_15_gram744_right.bind (run row36653Orientation.signs 19 0x3241432132404286328564536582824142314380428664536582408153804380318082508150) = box36653_15_gram746_run16 :=
  run_from_eq row36653Orientation.signs 8 11 0x3241432132404286328564536582824142314380428664536582408153804380318082508150 box36653_15_gram746_run0_eq (run_from_eq row36653Orientation.signs 8 3 0x32414321324042863285645365828241423143804286 box36653_15_gram746_run8_eq (box36653_15_gram746_run16_eq))

def box36653_15_gram746 : Tree 11 := .close 19 0x3241432132404286328564536582824142314380428664536582408153804380318082508150
private theorem box36653_15_gram746_checked : box36653_15_gram746.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram744_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram746_run (by decide +kernel)

def box36653_15_gram744 : Tree 11 := .split 2 0x42512150 0 8 (115145091884018) box36653_15_gram745 box36653_15_gram746
private theorem box36653_15_gram744_checked : box36653_15_gram744.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram743_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram744_run box36653_15_gram744_left_eq box36653_15_gram744_right_eq box36653_15_gram745_checked box36653_15_gram746_checked

private def box36653_15_gram747_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram743_right.bind (run row36653Orientation.signs 2 0x42512150))).map Grid.toRows)
private def box36653_15_gram747_run0 : Option (Grid 11) := box36653_15_gram747_run0Rows.map Grid.ofRows
private theorem box36653_15_gram747_run0_eq : (box36653_15_gram743_right.bind (run row36653Orientation.signs 2 0x42512150)) = box36653_15_gram747_run0 := by decide +kernel

private theorem box36653_15_gram747_run : box36653_15_gram743_right.bind (run row36653Orientation.signs 2 0x42512150) = box36653_15_gram747_run0 :=
  box36653_15_gram747_run0_eq

private def box36653_15_gram747_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram747_run0 0 0 0 8 (115145091884018) false).map Grid.toRows)
private def box36653_15_gram747_left : Option (Grid 11) := box36653_15_gram747_leftRows.map Grid.ofRows
private theorem box36653_15_gram747_left_eq : splitChild? row36653Orientation.signs box36653_15_gram747_run0 0 0 0 8 (115145091884018) false = box36653_15_gram747_left := by decide +kernel

private def box36653_15_gram747_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram747_run0 0 0 0 8 (115145091884018) true).map Grid.toRows)
private def box36653_15_gram747_right : Option (Grid 11) := box36653_15_gram747_rightRows.map Grid.ofRows
private theorem box36653_15_gram747_right_eq : splitChild? row36653Orientation.signs box36653_15_gram747_run0 0 0 0 8 (115145091884018) true = box36653_15_gram747_right := by decide +kernel

private def box36653_15_gram748_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram747_left.bind (run row36653Orientation.signs 8 0x4032405132414231432132604286546364536582603254a1824132104286a18564536582423153804380318082508150))).map Grid.toRows)
private def box36653_15_gram748_run0 : Option (Grid 11) := box36653_15_gram748_run0Rows.map Grid.ofRows
private theorem box36653_15_gram748_run0_eq : (box36653_15_gram747_left.bind (run row36653Orientation.signs 8 0x4032405132414231432132604286546364536582603254a1824132104286a18564536582423153804380318082508150)) = box36653_15_gram748_run0 := by decide +kernel

private def box36653_15_gram748_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram748_run0.bind (run row36653Orientation.signs 8 0x4032405132414231432132604286546364536582603254a1824132104286a185))).map Grid.toRows)
private def box36653_15_gram748_run8 : Option (Grid 11) := box36653_15_gram748_run8Rows.map Grid.ofRows
private theorem box36653_15_gram748_run8_eq : (box36653_15_gram748_run0.bind (run row36653Orientation.signs 8 0x4032405132414231432132604286546364536582603254a1824132104286a185)) = box36653_15_gram748_run8 := by decide +kernel

private def box36653_15_gram748_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram748_run8.bind (run row36653Orientation.signs 8 0x40324051324142314321326042865463))).map Grid.toRows)
private def box36653_15_gram748_run16 : Option (Grid 11) := box36653_15_gram748_run16Rows.map Grid.ofRows
private theorem box36653_15_gram748_run16_eq : (box36653_15_gram748_run8.bind (run row36653Orientation.signs 8 0x40324051324142314321326042865463)) = box36653_15_gram748_run16 := by decide +kernel

private theorem box36653_15_gram748_run : box36653_15_gram747_left.bind (run row36653Orientation.signs 24 0x4032405132414231432132604286546364536582603254a1824132104286a18564536582423153804380318082508150) = box36653_15_gram748_run16 :=
  run_from_eq row36653Orientation.signs 8 16 0x4032405132414231432132604286546364536582603254a1824132104286a18564536582423153804380318082508150 box36653_15_gram748_run0_eq (run_from_eq row36653Orientation.signs 8 8 0x4032405132414231432132604286546364536582603254a1824132104286a185 box36653_15_gram748_run8_eq (box36653_15_gram748_run16_eq))

def box36653_15_gram748 : Tree 11 := .close 24 0x4032405132414231432132604286546364536582603254a1824132104286a18564536582423153804380318082508150
private theorem box36653_15_gram748_checked : box36653_15_gram748.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram747_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram748_run (by decide +kernel)

private def box36653_15_gram749_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram747_right.bind (run row36653Orientation.signs 8 0x4251543143215486428664856453658282414286645365825431423153804380318082508150))).map Grid.toRows)
private def box36653_15_gram749_run0 : Option (Grid 11) := box36653_15_gram749_run0Rows.map Grid.ofRows
private theorem box36653_15_gram749_run0_eq : (box36653_15_gram747_right.bind (run row36653Orientation.signs 8 0x4251543143215486428664856453658282414286645365825431423153804380318082508150)) = box36653_15_gram749_run0 := by decide +kernel

private def box36653_15_gram749_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram749_run0.bind (run row36653Orientation.signs 8 0x42515431432154864286648564536582824142866453))).map Grid.toRows)
private def box36653_15_gram749_run8 : Option (Grid 11) := box36653_15_gram749_run8Rows.map Grid.ofRows
private theorem box36653_15_gram749_run8_eq : (box36653_15_gram749_run0.bind (run row36653Orientation.signs 8 0x42515431432154864286648564536582824142866453)) = box36653_15_gram749_run8 := by decide +kernel

private def box36653_15_gram749_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram749_run8.bind (run row36653Orientation.signs 3 0x425154314321))).map Grid.toRows)
private def box36653_15_gram749_run16 : Option (Grid 11) := box36653_15_gram749_run16Rows.map Grid.ofRows
private theorem box36653_15_gram749_run16_eq : (box36653_15_gram749_run8.bind (run row36653Orientation.signs 3 0x425154314321)) = box36653_15_gram749_run16 := by decide +kernel

private theorem box36653_15_gram749_run : box36653_15_gram747_right.bind (run row36653Orientation.signs 19 0x4251543143215486428664856453658282414286645365825431423153804380318082508150) = box36653_15_gram749_run16 :=
  run_from_eq row36653Orientation.signs 8 11 0x4251543143215486428664856453658282414286645365825431423153804380318082508150 box36653_15_gram749_run0_eq (run_from_eq row36653Orientation.signs 8 3 0x42515431432154864286648564536582824142866453 box36653_15_gram749_run8_eq (box36653_15_gram749_run16_eq))

def box36653_15_gram749 : Tree 11 := .close 19 0x4251543143215486428664856453658282414286645365825431423153804380318082508150
private theorem box36653_15_gram749_checked : box36653_15_gram749.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram747_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram749_run (by decide +kernel)

def box36653_15_gram747 : Tree 11 := .split 2 0x42512150 0 8 (115145091884018) box36653_15_gram748 box36653_15_gram749
private theorem box36653_15_gram747_checked : box36653_15_gram747.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram743_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram747_run box36653_15_gram747_left_eq box36653_15_gram747_right_eq box36653_15_gram748_checked box36653_15_gram749_checked

def box36653_15_gram743 : Tree 11 := .split 0 0x0 0 5 (188816934543098) box36653_15_gram744 box36653_15_gram747
private theorem box36653_15_gram743_checked : box36653_15_gram743.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram742_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram743_run box36653_15_gram743_left_eq box36653_15_gram743_right_eq box36653_15_gram744_checked box36653_15_gram747_checked

private def box36653_15_gram750_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram742_right.bind (run row36653Orientation.signs 8 0x50616051615065206184645360526520654360434380534054a1405154a8a18553808150))).map Grid.toRows)
private def box36653_15_gram750_run0 : Option (Grid 11) := box36653_15_gram750_run0Rows.map Grid.ofRows
private theorem box36653_15_gram750_run0_eq : (box36653_15_gram742_right.bind (run row36653Orientation.signs 8 0x50616051615065206184645360526520654360434380534054a1405154a8a18553808150)) = box36653_15_gram750_run0 := by decide +kernel

private def box36653_15_gram750_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram750_run0.bind (run row36653Orientation.signs 8 0x5061605161506520618464536052652065436043))).map Grid.toRows)
private def box36653_15_gram750_run8 : Option (Grid 11) := box36653_15_gram750_run8Rows.map Grid.ofRows
private theorem box36653_15_gram750_run8_eq : (box36653_15_gram750_run0.bind (run row36653Orientation.signs 8 0x5061605161506520618464536052652065436043)) = box36653_15_gram750_run8 := by decide +kernel

private def box36653_15_gram750_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram750_run8.bind (run row36653Orientation.signs 2 0x50616051))).map Grid.toRows)
private def box36653_15_gram750_run16 : Option (Grid 11) := box36653_15_gram750_run16Rows.map Grid.ofRows
private theorem box36653_15_gram750_run16_eq : (box36653_15_gram750_run8.bind (run row36653Orientation.signs 2 0x50616051)) = box36653_15_gram750_run16 := by decide +kernel

private theorem box36653_15_gram750_run : box36653_15_gram742_right.bind (run row36653Orientation.signs 18 0x50616051615065206184645360526520654360434380534054a1405154a8a18553808150) = box36653_15_gram750_run16 :=
  run_from_eq row36653Orientation.signs 8 10 0x50616051615065206184645360526520654360434380534054a1405154a8a18553808150 box36653_15_gram750_run0_eq (run_from_eq row36653Orientation.signs 8 2 0x5061605161506520618464536052652065436043 box36653_15_gram750_run8_eq (box36653_15_gram750_run16_eq))

def box36653_15_gram750 : Tree 11 := .close 18 0x50616051615065206184645360526520654360434380534054a1405154a8a18553808150
private theorem box36653_15_gram750_checked : box36653_15_gram750.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram742_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram750_run (by decide +kernel)

def box36653_15_gram742 : Tree 11 := .split 3 0x531031808150 5 8 (-29194608781758) box36653_15_gram743 box36653_15_gram750
private theorem box36653_15_gram742_checked : box36653_15_gram742.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram741_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram742_run box36653_15_gram742_left_eq box36653_15_gram742_right_eq box36653_15_gram743_checked box36653_15_gram750_checked

private def box36653_15_gram751_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram741_right.bind (run row36653Orientation.signs 5 0x81303120608340833180))).map Grid.toRows)
private def box36653_15_gram751_run0 : Option (Grid 11) := box36653_15_gram751_run0Rows.map Grid.ofRows
private theorem box36653_15_gram751_run0_eq : (box36653_15_gram741_right.bind (run row36653Orientation.signs 5 0x81303120608340833180)) = box36653_15_gram751_run0 := by decide +kernel

private theorem box36653_15_gram751_run : box36653_15_gram741_right.bind (run row36653Orientation.signs 5 0x81303120608340833180) = box36653_15_gram751_run0 :=
  box36653_15_gram751_run0_eq

private def box36653_15_gram751_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram751_run0 0 0 5 8 (-29194608781758) false).map Grid.toRows)
private def box36653_15_gram751_left : Option (Grid 11) := box36653_15_gram751_leftRows.map Grid.ofRows
private theorem box36653_15_gram751_left_eq : splitChild? row36653Orientation.signs box36653_15_gram751_run0 0 0 5 8 (-29194608781758) false = box36653_15_gram751_left := by decide +kernel

private def box36653_15_gram751_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram751_run0 0 0 5 8 (-29194608781758) true).map Grid.toRows)
private def box36653_15_gram751_right : Option (Grid 11) := box36653_15_gram751_rightRows.map Grid.ofRows
private theorem box36653_15_gram751_right_eq : splitChild? row36653Orientation.signs box36653_15_gram751_run0 0 0 5 8 (-29194608781758) true = box36653_15_gram751_right := by decide +kernel

private theorem box36653_15_gram752_run : box36653_15_gram751_left.bind (run row36653Orientation.signs 0 0x0) = box36653_15_gram751_left :=
  run_from_zero row36653Orientation.signs 0 box36653_15_gram751_left

private def box36653_15_gram752_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram751_left 0 0 0 5 (188816934543098) false).map Grid.toRows)
private def box36653_15_gram752_left : Option (Grid 11) := box36653_15_gram752_leftRows.map Grid.ofRows
private theorem box36653_15_gram752_left_eq : splitChild? row36653Orientation.signs box36653_15_gram751_left 0 0 0 5 (188816934543098) false = box36653_15_gram752_left := by decide +kernel

private def box36653_15_gram752_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram751_left 0 0 0 5 (188816934543098) true).map Grid.toRows)
private def box36653_15_gram752_right : Option (Grid 11) := box36653_15_gram752_rightRows.map Grid.ofRows
private theorem box36653_15_gram752_right_eq : splitChild? row36653Orientation.signs box36653_15_gram751_left 0 0 0 5 (188816934543098) true = box36653_15_gram752_right := by decide +kernel

private def box36653_15_gram753_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram752_left.bind (run row36653Orientation.signs 8 0x618464834380612031204210815021505310))).map Grid.toRows)
private def box36653_15_gram753_run0 : Option (Grid 11) := box36653_15_gram753_run0Rows.map Grid.ofRows
private theorem box36653_15_gram753_run0_eq : (box36653_15_gram752_left.bind (run row36653Orientation.signs 8 0x618464834380612031204210815021505310)) = box36653_15_gram753_run0 := by decide +kernel

private def box36653_15_gram753_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram753_run0.bind (run row36653Orientation.signs 1 0x6184))).map Grid.toRows)
private def box36653_15_gram753_run8 : Option (Grid 11) := box36653_15_gram753_run8Rows.map Grid.ofRows
private theorem box36653_15_gram753_run8_eq : (box36653_15_gram753_run0.bind (run row36653Orientation.signs 1 0x6184)) = box36653_15_gram753_run8 := by decide +kernel

private theorem box36653_15_gram753_run : box36653_15_gram752_left.bind (run row36653Orientation.signs 9 0x618464834380612031204210815021505310) = box36653_15_gram753_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x618464834380612031204210815021505310 box36653_15_gram753_run0_eq (box36653_15_gram753_run8_eq)

private def box36653_15_gram753_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram753_run8 0 0 0 8 (139702372770378) false).map Grid.toRows)
private def box36653_15_gram753_left : Option (Grid 11) := box36653_15_gram753_leftRows.map Grid.ofRows
private theorem box36653_15_gram753_left_eq : splitChild? row36653Orientation.signs box36653_15_gram753_run8 0 0 0 8 (139702372770378) false = box36653_15_gram753_left := by decide +kernel

private def box36653_15_gram753_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram753_run8 0 0 0 8 (139702372770378) true).map Grid.toRows)
private def box36653_15_gram753_right : Option (Grid 11) := box36653_15_gram753_rightRows.map Grid.ofRows
private theorem box36653_15_gram753_right_eq : splitChild? row36653Orientation.signs box36653_15_gram753_run8 0 0 0 8 (139702372770378) true = box36653_15_gram753_right := by decide +kernel

private def box36653_15_gram754_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram753_left.bind (run row36653Orientation.signs 8 0x8542824142314380318081405410428640834051643154314321321042866184643153804380318082508150))).map Grid.toRows)
private def box36653_15_gram754_run0 : Option (Grid 11) := box36653_15_gram754_run0Rows.map Grid.ofRows
private theorem box36653_15_gram754_run0_eq : (box36653_15_gram753_left.bind (run row36653Orientation.signs 8 0x8542824142314380318081405410428640834051643154314321321042866184643153804380318082508150)) = box36653_15_gram754_run0 := by decide +kernel

private def box36653_15_gram754_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram754_run0.bind (run row36653Orientation.signs 8 0x85428241423143803180814054104286408340516431543143213210))).map Grid.toRows)
private def box36653_15_gram754_run8 : Option (Grid 11) := box36653_15_gram754_run8Rows.map Grid.ofRows
private theorem box36653_15_gram754_run8_eq : (box36653_15_gram754_run0.bind (run row36653Orientation.signs 8 0x85428241423143803180814054104286408340516431543143213210)) = box36653_15_gram754_run8 := by decide +kernel

private def box36653_15_gram754_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram754_run8.bind (run row36653Orientation.signs 6 0x854282414231438031808140))).map Grid.toRows)
private def box36653_15_gram754_run16 : Option (Grid 11) := box36653_15_gram754_run16Rows.map Grid.ofRows
private theorem box36653_15_gram754_run16_eq : (box36653_15_gram754_run8.bind (run row36653Orientation.signs 6 0x854282414231438031808140)) = box36653_15_gram754_run16 := by decide +kernel

private theorem box36653_15_gram754_run : box36653_15_gram753_left.bind (run row36653Orientation.signs 22 0x8542824142314380318081405410428640834051643154314321321042866184643153804380318082508150) = box36653_15_gram754_run16 :=
  run_from_eq row36653Orientation.signs 8 14 0x8542824142314380318081405410428640834051643154314321321042866184643153804380318082508150 box36653_15_gram754_run0_eq (run_from_eq row36653Orientation.signs 8 6 0x85428241423143803180814054104286408340516431543143213210 box36653_15_gram754_run8_eq (box36653_15_gram754_run16_eq))

def box36653_15_gram754 : Tree 11 := .close 22 0x8542824142314380318081405410428640834051643154314321321042866184643153804380318082508150
private theorem box36653_15_gram754_checked : box36653_15_gram754.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram753_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram754_run (by decide +kernel)

private def box36653_15_gram755_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram753_right.bind (run row36653Orientation.signs 8 0x64314380318081406120408664854063614360525431652053a843856584a3546052653164315431438053a86184a3544083658240516431543153804380318082508150))).map Grid.toRows)
private def box36653_15_gram755_run0 : Option (Grid 11) := box36653_15_gram755_run0Rows.map Grid.ofRows
private theorem box36653_15_gram755_run0_eq : (box36653_15_gram753_right.bind (run row36653Orientation.signs 8 0x64314380318081406120408664854063614360525431652053a843856584a3546052653164315431438053a86184a3544083658240516431543153804380318082508150)) = box36653_15_gram755_run0 := by decide +kernel

private def box36653_15_gram755_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram755_run0.bind (run row36653Orientation.signs 8 0x64314380318081406120408664854063614360525431652053a843856584a3546052653164315431438053a86184a35440836582))).map Grid.toRows)
private def box36653_15_gram755_run8 : Option (Grid 11) := box36653_15_gram755_run8Rows.map Grid.ofRows
private theorem box36653_15_gram755_run8_eq : (box36653_15_gram755_run0.bind (run row36653Orientation.signs 8 0x64314380318081406120408664854063614360525431652053a843856584a3546052653164315431438053a86184a35440836582)) = box36653_15_gram755_run8 := by decide +kernel

private def box36653_15_gram755_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram755_run8.bind (run row36653Orientation.signs 8 0x64314380318081406120408664854063614360525431652053a843856584a35460526531))).map Grid.toRows)
private def box36653_15_gram755_run16 : Option (Grid 11) := box36653_15_gram755_run16Rows.map Grid.ofRows
private theorem box36653_15_gram755_run16_eq : (box36653_15_gram755_run8.bind (run row36653Orientation.signs 8 0x64314380318081406120408664854063614360525431652053a843856584a35460526531)) = box36653_15_gram755_run16 := by decide +kernel

private def box36653_15_gram755_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram755_run16.bind (run row36653Orientation.signs 8 0x6431438031808140612040866485406361436052))).map Grid.toRows)
private def box36653_15_gram755_run24 : Option (Grid 11) := box36653_15_gram755_run24Rows.map Grid.ofRows
private theorem box36653_15_gram755_run24_eq : (box36653_15_gram755_run16.bind (run row36653Orientation.signs 8 0x6431438031808140612040866485406361436052)) = box36653_15_gram755_run24 := by decide +kernel

private def box36653_15_gram755_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram755_run24.bind (run row36653Orientation.signs 2 0x64314380))).map Grid.toRows)
private def box36653_15_gram755_run32 : Option (Grid 11) := box36653_15_gram755_run32Rows.map Grid.ofRows
private theorem box36653_15_gram755_run32_eq : (box36653_15_gram755_run24.bind (run row36653Orientation.signs 2 0x64314380)) = box36653_15_gram755_run32 := by decide +kernel

private theorem box36653_15_gram755_run : box36653_15_gram753_right.bind (run row36653Orientation.signs 34 0x64314380318081406120408664854063614360525431652053a843856584a3546052653164315431438053a86184a3544083658240516431543153804380318082508150) = box36653_15_gram755_run32 :=
  run_from_eq row36653Orientation.signs 8 26 0x64314380318081406120408664854063614360525431652053a843856584a3546052653164315431438053a86184a3544083658240516431543153804380318082508150 box36653_15_gram755_run0_eq (run_from_eq row36653Orientation.signs 8 18 0x64314380318081406120408664854063614360525431652053a843856584a3546052653164315431438053a86184a35440836582 box36653_15_gram755_run8_eq (run_from_eq row36653Orientation.signs 8 10 0x64314380318081406120408664854063614360525431652053a843856584a35460526531 box36653_15_gram755_run16_eq (run_from_eq row36653Orientation.signs 8 2 0x6431438031808140612040866485406361436052 box36653_15_gram755_run24_eq (box36653_15_gram755_run32_eq))))

def box36653_15_gram755 : Tree 11 := .close 34 0x64314380318081406120408664854063614360525431652053a843856584a3546052653164315431438053a86184a3544083658240516431543153804380318082508150
private theorem box36653_15_gram755_checked : box36653_15_gram755.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram753_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram755_run (by decide +kernel)

def box36653_15_gram753 : Tree 11 := .split 9 0x618464834380612031204210815021505310 0 8 (139702372770378) box36653_15_gram754 box36653_15_gram755
private theorem box36653_15_gram753_checked : box36653_15_gram753.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram752_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram753_run box36653_15_gram753_left_eq box36653_15_gram753_right_eq box36653_15_gram754_checked box36653_15_gram755_checked

private def box36653_15_gram756_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram752_right.bind (run row36653Orientation.signs 8 0x61846483405143808130532061203120321021506520))).map Grid.toRows)
private def box36653_15_gram756_run0 : Option (Grid 11) := box36653_15_gram756_run0Rows.map Grid.ofRows
private theorem box36653_15_gram756_run0_eq : (box36653_15_gram752_right.bind (run row36653Orientation.signs 8 0x61846483405143808130532061203120321021506520)) = box36653_15_gram756_run0 := by decide +kernel

private def box36653_15_gram756_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram756_run0.bind (run row36653Orientation.signs 3 0x618464834051))).map Grid.toRows)
private def box36653_15_gram756_run8 : Option (Grid 11) := box36653_15_gram756_run8Rows.map Grid.ofRows
private theorem box36653_15_gram756_run8_eq : (box36653_15_gram756_run0.bind (run row36653Orientation.signs 3 0x618464834051)) = box36653_15_gram756_run8 := by decide +kernel

private theorem box36653_15_gram756_run : box36653_15_gram752_right.bind (run row36653Orientation.signs 11 0x61846483405143808130532061203120321021506520) = box36653_15_gram756_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x61846483405143808130532061203120321021506520 box36653_15_gram756_run0_eq (box36653_15_gram756_run8_eq)

private def box36653_15_gram756_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram756_run8 0 0 0 8 (139702372770378) false).map Grid.toRows)
private def box36653_15_gram756_left : Option (Grid 11) := box36653_15_gram756_leftRows.map Grid.ofRows
private theorem box36653_15_gram756_left_eq : splitChild? row36653Orientation.signs box36653_15_gram756_run8 0 0 0 8 (139702372770378) false = box36653_15_gram756_left := by decide +kernel

private def box36653_15_gram756_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram756_run8 0 0 0 8 (139702372770378) true).map Grid.toRows)
private def box36653_15_gram756_right : Option (Grid 11) := box36653_15_gram756_rightRows.map Grid.ofRows
private theorem box36653_15_gram756_right_eq : splitChild? row36653Orientation.signs box36653_15_gram756_run8 0 0 0 8 (139702372770378) true = box36653_15_gram756_right := by decide +kernel

private def box36653_15_gram757_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram756_left.bind (run row36653Orientation.signs 8 0x1084816440636453614360524051543143803160652053206120312065106184406360523261643143803260652061206584614360524051643154314380618464536543405154315380438031808150))).map Grid.toRows)
private def box36653_15_gram757_run0 : Option (Grid 11) := box36653_15_gram757_run0Rows.map Grid.ofRows
private theorem box36653_15_gram757_run0_eq : (box36653_15_gram756_left.bind (run row36653Orientation.signs 8 0x1084816440636453614360524051543143803160652053206120312065106184406360523261643143803260652061206584614360524051643154314380618464536543405154315380438031808150)) = box36653_15_gram757_run0 := by decide +kernel

private def box36653_15_gram757_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram757_run0.bind (run row36653Orientation.signs 8 0x10848164406364536143605240515431438031606520532061203120651061844063605232616431438032606520612065846143605240516431543143806184))).map Grid.toRows)
private def box36653_15_gram757_run8 : Option (Grid 11) := box36653_15_gram757_run8Rows.map Grid.ofRows
private theorem box36653_15_gram757_run8_eq : (box36653_15_gram757_run0.bind (run row36653Orientation.signs 8 0x10848164406364536143605240515431438031606520532061203120651061844063605232616431438032606520612065846143605240516431543143806184)) = box36653_15_gram757_run8 := by decide +kernel

private def box36653_15_gram757_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram757_run8.bind (run row36653Orientation.signs 8 0x108481644063645361436052405154314380316065205320612031206510618440636052326164314380326065206120))).map Grid.toRows)
private def box36653_15_gram757_run16 : Option (Grid 11) := box36653_15_gram757_run16Rows.map Grid.ofRows
private theorem box36653_15_gram757_run16_eq : (box36653_15_gram757_run8.bind (run row36653Orientation.signs 8 0x108481644063645361436052405154314380316065205320612031206510618440636052326164314380326065206120)) = box36653_15_gram757_run16 := by decide +kernel

private def box36653_15_gram757_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram757_run16.bind (run row36653Orientation.signs 8 0x1084816440636453614360524051543143803160652053206120312065106184))).map Grid.toRows)
private def box36653_15_gram757_run24 : Option (Grid 11) := box36653_15_gram757_run24Rows.map Grid.ofRows
private theorem box36653_15_gram757_run24_eq : (box36653_15_gram757_run16.bind (run row36653Orientation.signs 8 0x1084816440636453614360524051543143803160652053206120312065106184)) = box36653_15_gram757_run24 := by decide +kernel

private def box36653_15_gram757_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram757_run24.bind (run row36653Orientation.signs 8 0x10848164406364536143605240515431))).map Grid.toRows)
private def box36653_15_gram757_run32 : Option (Grid 11) := box36653_15_gram757_run32Rows.map Grid.ofRows
private theorem box36653_15_gram757_run32_eq : (box36653_15_gram757_run24.bind (run row36653Orientation.signs 8 0x10848164406364536143605240515431)) = box36653_15_gram757_run32 := by decide +kernel

private theorem box36653_15_gram757_run : box36653_15_gram756_left.bind (run row36653Orientation.signs 40 0x1084816440636453614360524051543143803160652053206120312065106184406360523261643143803260652061206584614360524051643154314380618464536543405154315380438031808150) = box36653_15_gram757_run32 :=
  run_from_eq row36653Orientation.signs 8 32 0x1084816440636453614360524051543143803160652053206120312065106184406360523261643143803260652061206584614360524051643154314380618464536543405154315380438031808150 box36653_15_gram757_run0_eq (run_from_eq row36653Orientation.signs 8 24 0x10848164406364536143605240515431438031606520532061203120651061844063605232616431438032606520612065846143605240516431543143806184 box36653_15_gram757_run8_eq (run_from_eq row36653Orientation.signs 8 16 0x108481644063645361436052405154314380316065205320612031206510618440636052326164314380326065206120 box36653_15_gram757_run16_eq (run_from_eq row36653Orientation.signs 8 8 0x1084816440636453614360524051543143803160652053206120312065106184 box36653_15_gram757_run24_eq (box36653_15_gram757_run32_eq))))

def box36653_15_gram757 : Tree 11 := .close 40 0x1084816440636453614360524051543143803160652053206120312065106184406360523261643143803260652061206584614360524051643154314380618464536543405154315380438031808150
private theorem box36653_15_gram757_checked : box36653_15_gram757.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram756_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram757_run (by decide +kernel)

private def box36653_15_gram758_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram756_right.bind (run row36653Orientation.signs 8 0x543143803180546053408140813065205410548640866485658440636052405164315431438065206584605240516431543165805380438031808150))).map Grid.toRows)
private def box36653_15_gram758_run0 : Option (Grid 11) := box36653_15_gram758_run0Rows.map Grid.ofRows
private theorem box36653_15_gram758_run0_eq : (box36653_15_gram756_right.bind (run row36653Orientation.signs 8 0x543143803180546053408140813065205410548640866485658440636052405164315431438065206584605240516431543165805380438031808150)) = box36653_15_gram758_run0 := by decide +kernel

private def box36653_15_gram758_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram758_run0.bind (run row36653Orientation.signs 8 0x5431438031805460534081408130652054105486408664856584406360524051643154314380652065846052))).map Grid.toRows)
private def box36653_15_gram758_run8 : Option (Grid 11) := box36653_15_gram758_run8Rows.map Grid.ofRows
private theorem box36653_15_gram758_run8_eq : (box36653_15_gram758_run0.bind (run row36653Orientation.signs 8 0x5431438031805460534081408130652054105486408664856584406360524051643154314380652065846052)) = box36653_15_gram758_run8 := by decide +kernel

private def box36653_15_gram758_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram758_run8.bind (run row36653Orientation.signs 8 0x54314380318054605340814081306520541054864086648565844063))).map Grid.toRows)
private def box36653_15_gram758_run16 : Option (Grid 11) := box36653_15_gram758_run16Rows.map Grid.ofRows
private theorem box36653_15_gram758_run16_eq : (box36653_15_gram758_run8.bind (run row36653Orientation.signs 8 0x54314380318054605340814081306520541054864086648565844063)) = box36653_15_gram758_run16 := by decide +kernel

private def box36653_15_gram758_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram758_run16.bind (run row36653Orientation.signs 6 0x543143803180546053408140))).map Grid.toRows)
private def box36653_15_gram758_run24 : Option (Grid 11) := box36653_15_gram758_run24Rows.map Grid.ofRows
private theorem box36653_15_gram758_run24_eq : (box36653_15_gram758_run16.bind (run row36653Orientation.signs 6 0x543143803180546053408140)) = box36653_15_gram758_run24 := by decide +kernel

private theorem box36653_15_gram758_run : box36653_15_gram756_right.bind (run row36653Orientation.signs 30 0x543143803180546053408140813065205410548640866485658440636052405164315431438065206584605240516431543165805380438031808150) = box36653_15_gram758_run24 :=
  run_from_eq row36653Orientation.signs 8 22 0x543143803180546053408140813065205410548640866485658440636052405164315431438065206584605240516431543165805380438031808150 box36653_15_gram758_run0_eq (run_from_eq row36653Orientation.signs 8 14 0x5431438031805460534081408130652054105486408664856584406360524051643154314380652065846052 box36653_15_gram758_run8_eq (run_from_eq row36653Orientation.signs 8 6 0x54314380318054605340814081306520541054864086648565844063 box36653_15_gram758_run16_eq (box36653_15_gram758_run24_eq)))

def box36653_15_gram758 : Tree 11 := .close 30 0x543143803180546053408140813065205410548640866485658440636052405164315431438065206584605240516431543165805380438031808150
private theorem box36653_15_gram758_checked : box36653_15_gram758.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram756_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram758_run (by decide +kernel)

def box36653_15_gram756 : Tree 11 := .split 11 0x61846483405143808130532061203120321021506520 0 8 (139702372770378) box36653_15_gram757 box36653_15_gram758
private theorem box36653_15_gram756_checked : box36653_15_gram756.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram752_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram756_run box36653_15_gram756_left_eq box36653_15_gram756_right_eq box36653_15_gram757_checked box36653_15_gram758_checked

def box36653_15_gram752 : Tree 11 := .split 0 0x0 0 5 (188816934543098) box36653_15_gram753 box36653_15_gram756
private theorem box36653_15_gram752_checked : box36653_15_gram752.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram751_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram752_run box36653_15_gram752_left_eq box36653_15_gram752_right_eq box36653_15_gram753_checked box36653_15_gram756_checked

private def box36653_15_gram759_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram751_right.bind (run row36653Orientation.signs 8 0x605265206584604364a043805410a084405154a8a085))).map Grid.toRows)
private def box36653_15_gram759_run0 : Option (Grid 11) := box36653_15_gram759_run0Rows.map Grid.ofRows
private theorem box36653_15_gram759_run0_eq : (box36653_15_gram751_right.bind (run row36653Orientation.signs 8 0x605265206584604364a043805410a084405154a8a085)) = box36653_15_gram759_run0 := by decide +kernel

private def box36653_15_gram759_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram759_run0.bind (run row36653Orientation.signs 3 0x605265206584))).map Grid.toRows)
private def box36653_15_gram759_run8 : Option (Grid 11) := box36653_15_gram759_run8Rows.map Grid.ofRows
private theorem box36653_15_gram759_run8_eq : (box36653_15_gram759_run0.bind (run row36653Orientation.signs 3 0x605265206584)) = box36653_15_gram759_run8 := by decide +kernel

private theorem box36653_15_gram759_run : box36653_15_gram751_right.bind (run row36653Orientation.signs 11 0x605265206584604364a043805410a084405154a8a085) = box36653_15_gram759_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x605265206584604364a043805410a084405154a8a085 box36653_15_gram759_run0_eq (box36653_15_gram759_run8_eq)

def box36653_15_gram759 : Tree 11 := .close 11 0x605265206584604364a043805410a084405154a8a085
private theorem box36653_15_gram759_checked : box36653_15_gram759.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram751_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram759_run (by decide +kernel)

def box36653_15_gram751 : Tree 11 := .split 5 0x81303120608340833180 5 8 (-29194608781758) box36653_15_gram752 box36653_15_gram759
private theorem box36653_15_gram751_checked : box36653_15_gram751.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram741_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram751_run box36653_15_gram751_left_eq box36653_15_gram751_right_eq box36653_15_gram752_checked box36653_15_gram759_checked

def box36653_15_gram741 : Tree 11 := .split 1 0x2150 0 8 (127423732327198) box36653_15_gram742 box36653_15_gram751
private theorem box36653_15_gram741_checked : box36653_15_gram741.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram721_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram741_run box36653_15_gram741_left_eq box36653_15_gram741_right_eq box36653_15_gram742_checked box36653_15_gram751_checked

def box36653_15_gram721 : Tree 11 := .split 0 0x0 0 5 (176538294099918) box36653_15_gram722 box36653_15_gram741
theorem box36653_15_gram721_checked : box36653_15_gram721.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram673_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram721_run box36653_15_gram721_left_eq box36653_15_gram721_right_eq box36653_15_gram722_checked box36653_15_gram741_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
