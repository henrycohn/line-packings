module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box01.Bounds

/-! # Gram checks for row 19941 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_1_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_1_gram3_right.bind (run row19941Orientation.signs 1 0xb731))).map Grid.toRows)
private def box19941_1_gram57_run0 : Option (Grid 12) := box19941_1_gram57_run0Rows.map Grid.ofRows
private theorem box19941_1_gram57_run0_eq : (box19941_1_gram3_right.bind (run row19941Orientation.signs 1 0xb731)) = box19941_1_gram57_run0 := by decide +kernel

private theorem box19941_1_gram57_run : box19941_1_gram3_right.bind (run row19941Orientation.signs 1 0xb731) = box19941_1_gram57_run0 :=
  box19941_1_gram57_run0_eq

private def box19941_1_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_1_gram57_run0 0 0 4 11 (61648127543458) false).map Grid.toRows)
private def box19941_1_gram57_left : Option (Grid 12) := box19941_1_gram57_leftRows.map Grid.ofRows
private theorem box19941_1_gram57_left_eq : splitChild? row19941Orientation.signs box19941_1_gram57_run0 0 0 4 11 (61648127543458) false = box19941_1_gram57_left := by decide +kernel

private def box19941_1_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_1_gram57_run0 0 0 4 11 (61648127543458) true).map Grid.toRows)
private def box19941_1_gram57_right : Option (Grid 12) := box19941_1_gram57_rightRows.map Grid.ofRows
private theorem box19941_1_gram57_right_eq : splitChild? row19941Orientation.signs box19941_1_gram57_run0 0 0 4 11 (61648127543458) true = box19941_1_gram57_right := by decide +kernel

private def box19941_1_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_1_gram57_left.bind (run row19941Orientation.signs 1 0xb341))).map Grid.toRows)
private def box19941_1_gram58_run0 : Option (Grid 12) := box19941_1_gram58_run0Rows.map Grid.ofRows
private theorem box19941_1_gram58_run0_eq : (box19941_1_gram57_left.bind (run row19941Orientation.signs 1 0xb341)) = box19941_1_gram58_run0 := by decide +kernel

private theorem box19941_1_gram58_run : box19941_1_gram57_left.bind (run row19941Orientation.signs 1 0xb341) = box19941_1_gram58_run0 :=
  box19941_1_gram58_run0_eq

private def box19941_1_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_1_gram58_run0 0 0 3 11 (-140790822318833) false).map Grid.toRows)
private def box19941_1_gram58_left : Option (Grid 12) := box19941_1_gram58_leftRows.map Grid.ofRows
private theorem box19941_1_gram58_left_eq : splitChild? row19941Orientation.signs box19941_1_gram58_run0 0 0 3 11 (-140790822318833) false = box19941_1_gram58_left := by decide +kernel

private def box19941_1_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_1_gram58_run0 0 0 3 11 (-140790822318833) true).map Grid.toRows)
private def box19941_1_gram58_right : Option (Grid 12) := box19941_1_gram58_rightRows.map Grid.ofRows
private theorem box19941_1_gram58_right_eq : splitChild? row19941Orientation.signs box19941_1_gram58_run0 0 0 3 11 (-140790822318833) true = box19941_1_gram58_right := by decide +kernel

private def box19941_1_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_1_gram58_left.bind (run row19941Orientation.signs 20 0xb031b1837183817387b381b3b073b341b731b183817387b381b343b1b341b1838173708187b381b3))).map Grid.toRows)
private def box19941_1_gram59_run0 : Option (Grid 12) := box19941_1_gram59_run0Rows.map Grid.ofRows
private theorem box19941_1_gram59_run0_eq : (box19941_1_gram58_left.bind (run row19941Orientation.signs 20 0xb031b1837183817387b381b3b073b341b731b183817387b381b343b1b341b1838173708187b381b3)) = box19941_1_gram59_run0 := by decide +kernel

private theorem box19941_1_gram59_run : box19941_1_gram58_left.bind (run row19941Orientation.signs 20 0xb031b1837183817387b381b3b073b341b731b183817387b381b343b1b341b1838173708187b381b3) = box19941_1_gram59_run0 :=
  box19941_1_gram59_run0_eq

private def box19941_1_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_1_gram59_run0 0 0 4 11 (37896595626460) false).map Grid.toRows)
private def box19941_1_gram59_left : Option (Grid 12) := box19941_1_gram59_leftRows.map Grid.ofRows
private theorem box19941_1_gram59_left_eq : splitChild? row19941Orientation.signs box19941_1_gram59_run0 0 0 4 11 (37896595626460) false = box19941_1_gram59_left := by decide +kernel

private def box19941_1_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_1_gram59_run0 0 0 4 11 (37896595626460) true).map Grid.toRows)
private def box19941_1_gram59_right : Option (Grid 12) := box19941_1_gram59_rightRows.map Grid.ofRows
private theorem box19941_1_gram59_right_eq : splitChild? row19941Orientation.signs box19941_1_gram59_run0 0 0 4 11 (37896595626460) true = box19941_1_gram59_right := by decide +kernel

private def box19941_1_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_1_gram59_left.bind (run row19941Orientation.signs 32 0x9341913093b890b890629231b031b94093b8918490626052923184b0b94093b850b4b0739062605254b1b341b731b94050b49184b18381739062605292319031403184b093b850b4918487b381b3b07354b143b1b341b73184b0))).map Grid.toRows)
private def box19941_1_gram60_run0 : Option (Grid 12) := box19941_1_gram60_run0Rows.map Grid.ofRows
private theorem box19941_1_gram60_run0_eq : (box19941_1_gram59_left.bind (run row19941Orientation.signs 32 0x9341913093b890b890629231b031b94093b8918490626052923184b0b94093b850b4b0739062605254b1b341b731b94050b49184b18381739062605292319031403184b093b850b4918487b381b3b07354b143b1b341b73184b0)) = box19941_1_gram60_run0 := by decide +kernel

private def box19941_1_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_1_gram60_run0.bind (run row19941Orientation.signs 13 0x9341913093b890b890629231b031b94093b89184906260529231))).map Grid.toRows)
private def box19941_1_gram60_run32 : Option (Grid 12) := box19941_1_gram60_run32Rows.map Grid.ofRows
private theorem box19941_1_gram60_run32_eq : (box19941_1_gram60_run0.bind (run row19941Orientation.signs 13 0x9341913093b890b890629231b031b94093b89184906260529231)) = box19941_1_gram60_run32 := by decide +kernel

private theorem box19941_1_gram60_run : box19941_1_gram59_left.bind (run row19941Orientation.signs 45 0x9341913093b890b890629231b031b94093b8918490626052923184b0b94093b850b4b0739062605254b1b341b731b94050b49184b18381739062605292319031403184b093b850b4918487b381b3b07354b143b1b341b73184b0) = box19941_1_gram60_run32 :=
  run_from_eq row19941Orientation.signs 32 13 0x9341913093b890b890629231b031b94093b8918490626052923184b0b94093b850b4b0739062605254b1b341b731b94050b49184b18381739062605292319031403184b093b850b4918487b381b3b07354b143b1b341b73184b0 box19941_1_gram60_run0_eq (box19941_1_gram60_run32_eq)

def box19941_1_gram60 : Tree 12 := .close 45 0x9341913093b890b890629231b031b94093b8918490626052923184b0b94093b850b4b0739062605254b1b341b731b94050b49184b18381739062605292319031403184b093b850b4918487b381b3b07354b143b1b341b73184b0
private theorem box19941_1_gram60_checked : box19941_1_gram60.checkToFrom row19941Orientation.signs (fun _ => false) box19941_1_gram59_left = true :=
  Tree.checkToFrom_close_eq box19941_1_gram60_run (by decide +kernel)

private def box19941_1_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_1_gram59_right.bind (run row19941Orientation.signs 32 0x4098907697b470b460b48094b0739062605250b19781b6718471b341b73187319231b0318031403184b064b043b0b9406120b6a7918487b381b3b18371838173b073a653906260528471b3418731923190318031403184b043b074ba93b8a3b7a5b450b4918487b381b3b07354b143b1b341b731403184b043b0))).map Grid.toRows)
private def box19941_1_gram61_run0 : Option (Grid 12) := box19941_1_gram61_run0Rows.map Grid.ofRows
private theorem box19941_1_gram61_run0_eq : (box19941_1_gram59_right.bind (run row19941Orientation.signs 32 0x4098907697b470b460b48094b0739062605250b19781b6718471b341b73187319231b0318031403184b064b043b0b9406120b6a7918487b381b3b18371838173b073a653906260528471b3418731923190318031403184b043b074ba93b8a3b7a5b450b4918487b381b3b07354b143b1b341b731403184b043b0)) = box19941_1_gram61_run0 := by decide +kernel

private def box19941_1_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_1_gram61_run0.bind (run row19941Orientation.signs 29 0x4098907697b470b460b48094b0739062605250b19781b6718471b341b73187319231b0318031403184b064b043b0b9406120b6a7918487b381b3))).map Grid.toRows)
private def box19941_1_gram61_run32 : Option (Grid 12) := box19941_1_gram61_run32Rows.map Grid.ofRows
private theorem box19941_1_gram61_run32_eq : (box19941_1_gram61_run0.bind (run row19941Orientation.signs 29 0x4098907697b470b460b48094b0739062605250b19781b6718471b341b73187319231b0318031403184b064b043b0b9406120b6a7918487b381b3)) = box19941_1_gram61_run32 := by decide +kernel

private theorem box19941_1_gram61_run : box19941_1_gram59_right.bind (run row19941Orientation.signs 61 0x4098907697b470b460b48094b0739062605250b19781b6718471b341b73187319231b0318031403184b064b043b0b9406120b6a7918487b381b3b18371838173b073a653906260528471b3418731923190318031403184b043b074ba93b8a3b7a5b450b4918487b381b3b07354b143b1b341b731403184b043b0) = box19941_1_gram61_run32 :=
  run_from_eq row19941Orientation.signs 32 29 0x4098907697b470b460b48094b0739062605250b19781b6718471b341b73187319231b0318031403184b064b043b0b9406120b6a7918487b381b3b18371838173b073a653906260528471b3418731923190318031403184b043b074ba93b8a3b7a5b450b4918487b381b3b07354b143b1b341b731403184b043b0 box19941_1_gram61_run0_eq (box19941_1_gram61_run32_eq)

def box19941_1_gram61 : Tree 12 := .close 61 0x4098907697b470b460b48094b0739062605250b19781b6718471b341b73187319231b0318031403184b064b043b0b9406120b6a7918487b381b3b18371838173b073a653906260528471b3418731923190318031403184b043b074ba93b8a3b7a5b450b4918487b381b3b07354b143b1b341b731403184b043b0
private theorem box19941_1_gram61_checked : box19941_1_gram61.checkToFrom row19941Orientation.signs (fun _ => false) box19941_1_gram59_right = true :=
  Tree.checkToFrom_close_eq box19941_1_gram61_run (by decide +kernel)

def box19941_1_gram59 : Tree 12 := .split 20 0xb031b1837183817387b381b3b073b341b731b183817387b381b343b1b341b1838173708187b381b3 4 11 (37896595626460) box19941_1_gram60 box19941_1_gram61
private theorem box19941_1_gram59_checked : box19941_1_gram59.checkToFrom row19941Orientation.signs (fun _ => false) box19941_1_gram58_left = true :=
  Tree.checkToFrom_split_eq box19941_1_gram59_run box19941_1_gram59_left_eq box19941_1_gram59_right_eq box19941_1_gram60_checked box19941_1_gram61_checked

private def box19941_1_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_1_gram58_right.bind (run row19941Orientation.signs 2 0x817387b3))).map Grid.toRows)
private def box19941_1_gram62_run0 : Option (Grid 12) := box19941_1_gram62_run0Rows.map Grid.ofRows
private theorem box19941_1_gram62_run0_eq : (box19941_1_gram58_right.bind (run row19941Orientation.signs 2 0x817387b3)) = box19941_1_gram62_run0 := by decide +kernel

private theorem box19941_1_gram62_run : box19941_1_gram58_right.bind (run row19941Orientation.signs 2 0x817387b3) = box19941_1_gram62_run0 :=
  box19941_1_gram62_run0_eq

private def box19941_1_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_1_gram62_run0 0 0 1 11 (85399659460456) false).map Grid.toRows)
private def box19941_1_gram62_left : Option (Grid 12) := box19941_1_gram62_leftRows.map Grid.ofRows
private theorem box19941_1_gram62_left_eq : splitChild? row19941Orientation.signs box19941_1_gram62_run0 0 0 1 11 (85399659460456) false = box19941_1_gram62_left := by decide +kernel

private def box19941_1_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_1_gram62_run0 0 0 1 11 (85399659460456) true).map Grid.toRows)
private def box19941_1_gram62_right : Option (Grid 12) := box19941_1_gram62_rightRows.map Grid.ofRows
private theorem box19941_1_gram62_right_eq : splitChild? row19941Orientation.signs box19941_1_gram62_run0 0 0 1 11 (85399659460456) true = box19941_1_gram62_right := by decide +kernel

private def box19941_1_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_1_gram62_left.bind (run row19941Orientation.signs 3 0xb251b051b731))).map Grid.toRows)
private def box19941_1_gram63_run0 : Option (Grid 12) := box19941_1_gram63_run0Rows.map Grid.ofRows
private theorem box19941_1_gram63_run0_eq : (box19941_1_gram62_left.bind (run row19941Orientation.signs 3 0xb251b051b731)) = box19941_1_gram63_run0 := by decide +kernel

private theorem box19941_1_gram63_run : box19941_1_gram62_left.bind (run row19941Orientation.signs 3 0xb251b051b731) = box19941_1_gram63_run0 :=
  box19941_1_gram63_run0_eq

private def box19941_1_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_1_gram63_run0 0 0 4 11 (37896595626460) false).map Grid.toRows)
private def box19941_1_gram63_left : Option (Grid 12) := box19941_1_gram63_leftRows.map Grid.ofRows
private theorem box19941_1_gram63_left_eq : splitChild? row19941Orientation.signs box19941_1_gram63_run0 0 0 4 11 (37896595626460) false = box19941_1_gram63_left := by decide +kernel

private def box19941_1_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_1_gram63_run0 0 0 4 11 (37896595626460) true).map Grid.toRows)
private def box19941_1_gram63_right : Option (Grid 12) := box19941_1_gram63_rightRows.map Grid.ofRows
private theorem box19941_1_gram63_right_eq : splitChild? row19941Orientation.signs box19941_1_gram63_run0 0 0 4 11 (37896595626460) true = box19941_1_gram63_right := by decide +kernel

private def box19941_1_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_1_gram63_left.bind (run row19941Orientation.signs 6 0xa3414351a2b5a5b4a1b454b1))).map Grid.toRows)
private def box19941_1_gram64_run0 : Option (Grid 12) := box19941_1_gram64_run0Rows.map Grid.ofRows
private theorem box19941_1_gram64_run0_eq : (box19941_1_gram63_left.bind (run row19941Orientation.signs 6 0xa3414351a2b5a5b4a1b454b1)) = box19941_1_gram64_run0 := by decide +kernel

private theorem box19941_1_gram64_run : box19941_1_gram63_left.bind (run row19941Orientation.signs 6 0xa3414351a2b5a5b4a1b454b1) = box19941_1_gram64_run0 :=
  box19941_1_gram64_run0_eq

private def box19941_1_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_1_gram64_run0 0 0 3 11 (-124971006848144) false).map Grid.toRows)
private def box19941_1_gram64_left : Option (Grid 12) := box19941_1_gram64_leftRows.map Grid.ofRows
private theorem box19941_1_gram64_left_eq : splitChild? row19941Orientation.signs box19941_1_gram64_run0 0 0 3 11 (-124971006848144) false = box19941_1_gram64_left := by decide +kernel

private def box19941_1_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_1_gram64_run0 0 0 3 11 (-124971006848144) true).map Grid.toRows)
private def box19941_1_gram64_right : Option (Grid 12) := box19941_1_gram64_rightRows.map Grid.ofRows
private theorem box19941_1_gram64_right_eq : splitChild? row19941Orientation.signs box19941_1_gram64_run0 0 0 3 11 (-124971006848144) true = box19941_1_gram64_right := by decide +kernel

private def box19941_1_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_1_gram64_left.bind (run row19941Orientation.signs 29 0xb6a7a671612060b4b6a7a671612060b4b67164b0b6a7a653615265326320605250b184b0b07370b171838173b073708193b887b381b3b671b731))).map Grid.toRows)
private def box19941_1_gram65_run0 : Option (Grid 12) := box19941_1_gram65_run0Rows.map Grid.ofRows
private theorem box19941_1_gram65_run0_eq : (box19941_1_gram64_left.bind (run row19941Orientation.signs 29 0xb6a7a671612060b4b6a7a671612060b4b67164b0b6a7a653615265326320605250b184b0b07370b171838173b073708193b887b381b3b671b731)) = box19941_1_gram65_run0 := by decide +kernel

private theorem box19941_1_gram65_run : box19941_1_gram64_left.bind (run row19941Orientation.signs 29 0xb6a7a671612060b4b6a7a671612060b4b67164b0b6a7a653615265326320605250b184b0b07370b171838173b073708193b887b381b3b671b731) = box19941_1_gram65_run0 :=
  box19941_1_gram65_run0_eq

private def box19941_1_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_1_gram65_run0 0 0 1 11 (73523893501957) false).map Grid.toRows)
private def box19941_1_gram65_left : Option (Grid 12) := box19941_1_gram65_leftRows.map Grid.ofRows
private theorem box19941_1_gram65_left_eq : splitChild? row19941Orientation.signs box19941_1_gram65_run0 0 0 1 11 (73523893501957) false = box19941_1_gram65_left := by decide +kernel

private def box19941_1_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_1_gram65_run0 0 0 1 11 (73523893501957) true).map Grid.toRows)
private def box19941_1_gram65_right : Option (Grid 12) := box19941_1_gram65_rightRows.map Grid.ofRows
private theorem box19941_1_gram65_right_eq : splitChild? row19941Orientation.signs box19941_1_gram65_run0 0 0 1 11 (73523893501957) true = box19941_1_gram65_right := by decide +kernel

private def box19941_1_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_1_gram65_left.bind (run row19941Orientation.signs 32 0x84b0b4908490b980b9404098809490626052653292319031632060b4918460526532b67184b064b063206120b6a761b460b4605250b140b1b671b051b73164b0))).map Grid.toRows)
private def box19941_1_gram66_run0 : Option (Grid 12) := box19941_1_gram66_run0Rows.map Grid.ofRows
private theorem box19941_1_gram66_run0_eq : (box19941_1_gram65_left.bind (run row19941Orientation.signs 32 0x84b0b4908490b980b9404098809490626052653292319031632060b4918460526532b67184b064b063206120b6a761b460b4605250b140b1b671b051b73164b0)) = box19941_1_gram66_run0 := by decide +kernel

private theorem box19941_1_gram66_run : box19941_1_gram65_left.bind (run row19941Orientation.signs 32 0x84b0b4908490b980b9404098809490626052653292319031632060b4918460526532b67184b064b063206120b6a761b460b4605250b140b1b671b051b73164b0) = box19941_1_gram66_run0 :=
  box19941_1_gram66_run0_eq

def box19941_1_gram66 : Tree 12 := .close 32 0x84b0b4908490b980b9404098809490626052653292319031632060b4918460526532b67184b064b063206120b6a761b460b4605250b140b1b671b051b73164b0
private theorem box19941_1_gram66_checked : box19941_1_gram66.checkToFrom row19941Orientation.signs (fun _ => false) box19941_1_gram65_left = true :=
  Tree.checkToFrom_close_eq box19941_1_gram66_run (by decide +kernel)

private def box19941_1_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_1_gram65_right.bind (run row19941Orientation.signs 18 0x84b0b4908490b9809062605250b140b19231903184b060b4918481b3b073b671b051b731))).map Grid.toRows)
private def box19941_1_gram67_run0 : Option (Grid 12) := box19941_1_gram67_run0Rows.map Grid.ofRows
private theorem box19941_1_gram67_run0_eq : (box19941_1_gram65_right.bind (run row19941Orientation.signs 18 0x84b0b4908490b9809062605250b140b19231903184b060b4918481b3b073b671b051b731)) = box19941_1_gram67_run0 := by decide +kernel

private theorem box19941_1_gram67_run : box19941_1_gram65_right.bind (run row19941Orientation.signs 18 0x84b0b4908490b9809062605250b140b19231903184b060b4918481b3b073b671b051b731) = box19941_1_gram67_run0 :=
  box19941_1_gram67_run0_eq

def box19941_1_gram67 : Tree 12 := .close 18 0x84b0b4908490b9809062605250b140b19231903184b060b4918481b3b073b671b051b731
private theorem box19941_1_gram67_checked : box19941_1_gram67.checkToFrom row19941Orientation.signs (fun _ => false) box19941_1_gram65_right = true :=
  Tree.checkToFrom_close_eq box19941_1_gram67_run (by decide +kernel)

def box19941_1_gram65 : Tree 12 := .split 29 0xb6a7a671612060b4b6a7a671612060b4b67164b0b6a7a653615265326320605250b184b0b07370b171838173b073708193b887b381b3b671b731 1 11 (73523893501957) box19941_1_gram66 box19941_1_gram67
private theorem box19941_1_gram65_checked : box19941_1_gram65.checkToFrom row19941Orientation.signs (fun _ => false) box19941_1_gram64_left = true :=
  Tree.checkToFrom_split_eq box19941_1_gram65_run box19941_1_gram65_left_eq box19941_1_gram65_right_eq box19941_1_gram66_checked box19941_1_gram67_checked

private def box19941_1_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_1_gram64_right.bind (run row19941Orientation.signs 4 0xb073708187b381b3))).map Grid.toRows)
private def box19941_1_gram68_run0 : Option (Grid 12) := box19941_1_gram68_run0Rows.map Grid.ofRows
private theorem box19941_1_gram68_run0_eq : (box19941_1_gram64_right.bind (run row19941Orientation.signs 4 0xb073708187b381b3)) = box19941_1_gram68_run0 := by decide +kernel

private theorem box19941_1_gram68_run : box19941_1_gram64_right.bind (run row19941Orientation.signs 4 0xb073708187b381b3) = box19941_1_gram68_run0 :=
  box19941_1_gram68_run0_eq

private def box19941_1_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_1_gram68_run0 0 0 1 11 (73523893501957) false).map Grid.toRows)
private def box19941_1_gram68_left : Option (Grid 12) := box19941_1_gram68_leftRows.map Grid.ofRows
private theorem box19941_1_gram68_left_eq : splitChild? row19941Orientation.signs box19941_1_gram68_run0 0 0 1 11 (73523893501957) false = box19941_1_gram68_left := by decide +kernel

private def box19941_1_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_1_gram68_run0 0 0 1 11 (73523893501957) true).map Grid.toRows)
private def box19941_1_gram68_right : Option (Grid 12) := box19941_1_gram68_rightRows.map Grid.ofRows
private theorem box19941_1_gram68_right_eq : splitChild? row19941Orientation.signs box19941_1_gram68_run0 0 0 1 11 (73523893501957) true = box19941_1_gram68_right := by decide +kernel

private def box19941_1_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_1_gram68_left.bind (run row19941Orientation.signs 3 0x10b3b051b031))).map Grid.toRows)
private def box19941_1_gram69_run0 : Option (Grid 12) := box19941_1_gram69_run0Rows.map Grid.ofRows
private theorem box19941_1_gram69_run0_eq : (box19941_1_gram68_left.bind (run row19941Orientation.signs 3 0x10b3b051b031)) = box19941_1_gram69_run0 := by decide +kernel

private theorem box19941_1_gram69_run : box19941_1_gram68_left.bind (run row19941Orientation.signs 3 0x10b3b051b031) = box19941_1_gram69_run0 :=
  box19941_1_gram69_run0_eq

def box19941_1_gram69 : Tree 12 := .close 3 0x10b3b051b031
private theorem box19941_1_gram69_checked : box19941_1_gram69.checkToFrom row19941Orientation.signs (fun _ => false) box19941_1_gram68_left = true :=
  Tree.checkToFrom_close_eq box19941_1_gram69_run (by decide +kernel)

private def box19941_1_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_1_gram68_right.bind (run row19941Orientation.signs 32 0xa362a34163b0b62063203210b6a721b560b4a2b3b25353626052a63250b140b1b6714351a34164b0b7302130632061203210b6a721b5a2b3b073a653b253a2535362b65265327081435121306320321021b581b3b253605254b150b1b251b051b731))).map Grid.toRows)
private def box19941_1_gram70_run0 : Option (Grid 12) := box19941_1_gram70_run0Rows.map Grid.ofRows
private theorem box19941_1_gram70_run0_eq : (box19941_1_gram68_right.bind (run row19941Orientation.signs 32 0xa362a34163b0b62063203210b6a721b560b4a2b3b25353626052a63250b140b1b6714351a34164b0b7302130632061203210b6a721b5a2b3b073a653b253a2535362b65265327081435121306320321021b581b3b253605254b150b1b251b051b731)) = box19941_1_gram70_run0 := by decide +kernel

private def box19941_1_gram70_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_1_gram70_run0.bind (run row19941Orientation.signs 17 0xa362a34163b0b62063203210b6a721b560b4a2b3b25353626052a63250b140b1b671))).map Grid.toRows)
private def box19941_1_gram70_run32 : Option (Grid 12) := box19941_1_gram70_run32Rows.map Grid.ofRows
private theorem box19941_1_gram70_run32_eq : (box19941_1_gram70_run0.bind (run row19941Orientation.signs 17 0xa362a34163b0b62063203210b6a721b560b4a2b3b25353626052a63250b140b1b671)) = box19941_1_gram70_run32 := by decide +kernel

private theorem box19941_1_gram70_run : box19941_1_gram68_right.bind (run row19941Orientation.signs 49 0xa362a34163b0b62063203210b6a721b560b4a2b3b25353626052a63250b140b1b6714351a34164b0b7302130632061203210b6a721b5a2b3b073a653b253a2535362b65265327081435121306320321021b581b3b253605254b150b1b251b051b731) = box19941_1_gram70_run32 :=
  run_from_eq row19941Orientation.signs 32 17 0xa362a34163b0b62063203210b6a721b560b4a2b3b25353626052a63250b140b1b6714351a34164b0b7302130632061203210b6a721b5a2b3b073a653b253a2535362b65265327081435121306320321021b581b3b253605254b150b1b251b051b731 box19941_1_gram70_run0_eq (box19941_1_gram70_run32_eq)

def box19941_1_gram70 : Tree 12 := .close 49 0xa362a34163b0b62063203210b6a721b560b4a2b3b25353626052a63250b140b1b6714351a34164b0b7302130632061203210b6a721b5a2b3b073a653b253a2535362b65265327081435121306320321021b581b3b253605254b150b1b251b051b731
private theorem box19941_1_gram70_checked : box19941_1_gram70.checkToFrom row19941Orientation.signs (fun _ => false) box19941_1_gram68_right = true :=
  Tree.checkToFrom_close_eq box19941_1_gram70_run (by decide +kernel)

def box19941_1_gram68 : Tree 12 := .split 4 0xb073708187b381b3 1 11 (73523893501957) box19941_1_gram69 box19941_1_gram70
private theorem box19941_1_gram68_checked : box19941_1_gram68.checkToFrom row19941Orientation.signs (fun _ => false) box19941_1_gram64_right = true :=
  Tree.checkToFrom_split_eq box19941_1_gram68_run box19941_1_gram68_left_eq box19941_1_gram68_right_eq box19941_1_gram69_checked box19941_1_gram70_checked

def box19941_1_gram64 : Tree 12 := .split 6 0xa3414351a2b5a5b4a1b454b1 3 11 (-124971006848144) box19941_1_gram65 box19941_1_gram68
private theorem box19941_1_gram64_checked : box19941_1_gram64.checkToFrom row19941Orientation.signs (fun _ => false) box19941_1_gram63_left = true :=
  Tree.checkToFrom_split_eq box19941_1_gram64_run box19941_1_gram64_left_eq box19941_1_gram64_right_eq box19941_1_gram65_checked box19941_1_gram68_checked

private def box19941_1_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_1_gram63_right.bind (run row19941Orientation.signs 32 0x637575b46152653274bab6a7637575b4b754b073a653653274ba637575b4b7546532632074ba75b4b754605250b174ba617575b4b754b07374ba75b4b75474ba71ba75b4b754703174ba75b4b75474ba71ba75b4b75474bab754a34175ba74ba70b4b7544351a05175ba74baa5b4a1b474b154b1))).map Grid.toRows)
private def box19941_1_gram71_run0 : Option (Grid 12) := box19941_1_gram71_run0Rows.map Grid.ofRows
private theorem box19941_1_gram71_run0_eq : (box19941_1_gram63_right.bind (run row19941Orientation.signs 32 0x637575b46152653274bab6a7637575b4b754b073a653653274ba637575b4b7546532632074ba75b4b754605250b174ba617575b4b754b07374ba75b4b75474ba71ba75b4b754703174ba75b4b75474ba71ba75b4b75474bab754a34175ba74ba70b4b7544351a05175ba74baa5b4a1b474b154b1)) = box19941_1_gram71_run0 := by decide +kernel

private def box19941_1_gram71_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_1_gram71_run0.bind (run row19941Orientation.signs 26 0x637575b46152653274bab6a7637575b4b754b073a653653274ba637575b4b7546532632074ba75b4b754605250b174ba617575b4))).map Grid.toRows)
private def box19941_1_gram71_run32 : Option (Grid 12) := box19941_1_gram71_run32Rows.map Grid.ofRows
private theorem box19941_1_gram71_run32_eq : (box19941_1_gram71_run0.bind (run row19941Orientation.signs 26 0x637575b46152653274bab6a7637575b4b754b073a653653274ba637575b4b7546532632074ba75b4b754605250b174ba617575b4)) = box19941_1_gram71_run32 := by decide +kernel

private theorem box19941_1_gram71_run : box19941_1_gram63_right.bind (run row19941Orientation.signs 58 0x637575b46152653274bab6a7637575b4b754b073a653653274ba637575b4b7546532632074ba75b4b754605250b174ba617575b4b754b07374ba75b4b75474ba71ba75b4b754703174ba75b4b75474ba71ba75b4b75474bab754a34175ba74ba70b4b7544351a05175ba74baa5b4a1b474b154b1) = box19941_1_gram71_run32 :=
  run_from_eq row19941Orientation.signs 32 26 0x637575b46152653274bab6a7637575b4b754b073a653653274ba637575b4b7546532632074ba75b4b754605250b174ba617575b4b754b07374ba75b4b75474ba71ba75b4b754703174ba75b4b75474ba71ba75b4b75474bab754a34175ba74ba70b4b7544351a05175ba74baa5b4a1b474b154b1 box19941_1_gram71_run0_eq (box19941_1_gram71_run32_eq)

private def box19941_1_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_1_gram71_run32 0 0 3 11 (-124971006848144) false).map Grid.toRows)
private def box19941_1_gram71_left : Option (Grid 12) := box19941_1_gram71_leftRows.map Grid.ofRows
private theorem box19941_1_gram71_left_eq : splitChild? row19941Orientation.signs box19941_1_gram71_run32 0 0 3 11 (-124971006848144) false = box19941_1_gram71_left := by decide +kernel

private def box19941_1_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_1_gram71_run32 0 0 3 11 (-124971006848144) true).map Grid.toRows)
private def box19941_1_gram71_right : Option (Grid 12) := box19941_1_gram71_rightRows.map Grid.ofRows
private theorem box19941_1_gram71_right_eq : splitChild? row19941Orientation.signs box19941_1_gram71_run32 0 0 3 11 (-124971006848144) true = box19941_1_gram71_right := by decide +kernel

private def box19941_1_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_1_gram71_left.bind (run row19941Orientation.signs 32 0x30b88094b054906250629271726161b460b49764b6546532903164b0b680b6a76375869491847253653264b184b0a6806120b6a7a087637575b461b4a0b460b486948173a6536052653264b150b140b1a8b084b074bab6a7a087637561b4a8b387b381b3b073a653653264b140b1b671b731))).map Grid.toRows)
private def box19941_1_gram72_run0 : Option (Grid 12) := box19941_1_gram72_run0Rows.map Grid.ofRows
private theorem box19941_1_gram72_run0_eq : (box19941_1_gram71_left.bind (run row19941Orientation.signs 32 0x30b88094b054906250629271726161b460b49764b6546532903164b0b680b6a76375869491847253653264b184b0a6806120b6a7a087637575b461b4a0b460b486948173a6536052653264b150b140b1a8b084b074bab6a7a087637561b4a8b387b381b3b073a653653264b140b1b671b731)) = box19941_1_gram72_run0 := by decide +kernel

private def box19941_1_gram72_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_1_gram72_run0.bind (run row19941Orientation.signs 25 0x30b88094b054906250629271726161b460b49764b6546532903164b0b680b6a76375869491847253653264b184b0a6806120))).map Grid.toRows)
private def box19941_1_gram72_run32 : Option (Grid 12) := box19941_1_gram72_run32Rows.map Grid.ofRows
private theorem box19941_1_gram72_run32_eq : (box19941_1_gram72_run0.bind (run row19941Orientation.signs 25 0x30b88094b054906250629271726161b460b49764b6546532903164b0b680b6a76375869491847253653264b184b0a6806120)) = box19941_1_gram72_run32 := by decide +kernel

private theorem box19941_1_gram72_run : box19941_1_gram71_left.bind (run row19941Orientation.signs 57 0x30b88094b054906250629271726161b460b49764b6546532903164b0b680b6a76375869491847253653264b184b0a6806120b6a7a087637575b461b4a0b460b486948173a6536052653264b150b140b1a8b084b074bab6a7a087637561b4a8b387b381b3b073a653653264b140b1b671b731) = box19941_1_gram72_run32 :=
  run_from_eq row19941Orientation.signs 32 25 0x30b88094b054906250629271726161b460b49764b6546532903164b0b680b6a76375869491847253653264b184b0a6806120b6a7a087637575b461b4a0b460b486948173a6536052653264b150b140b1a8b084b074bab6a7a087637561b4a8b387b381b3b073a653653264b140b1b671b731 box19941_1_gram72_run0_eq (box19941_1_gram72_run32_eq)

def box19941_1_gram72 : Tree 12 := .close 57 0x30b88094b054906250629271726161b460b49764b6546532903164b0b680b6a76375869491847253653264b184b0a6806120b6a7a087637575b461b4a0b460b486948173a6536052653264b150b140b1a8b084b074bab6a7a087637561b4a8b387b381b3b073a653653264b140b1b671b731
private theorem box19941_1_gram72_checked : box19941_1_gram72.checkToFrom row19941Orientation.signs (fun _ => false) box19941_1_gram71_left = true :=
  Tree.checkToFrom_close_eq box19941_1_gram72_run (by decide +kernel)

private def box19941_1_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_1_gram71_right.bind (run row19941Orientation.signs 32 0x40b6b0a6a07640b5a6b4a0b460b4b064b054a6b3b653506260526532b6a164b063b061b0b630b6a761b460b4b65460526532a6b150b140b164b0b68063206120b6a761b460b48694b073a6536052653264b150b140b1b67184b0b7306120a3b7b6a7637561b460b4b754b073a6536052653264b150b140b1b671))).map Grid.toRows)
private def box19941_1_gram73_run0 : Option (Grid 12) := box19941_1_gram73_run0Rows.map Grid.ofRows
private theorem box19941_1_gram73_run0_eq : (box19941_1_gram71_right.bind (run row19941Orientation.signs 32 0x40b6b0a6a07640b5a6b4a0b460b4b064b054a6b3b653506260526532b6a164b063b061b0b630b6a761b460b4b65460526532a6b150b140b164b0b68063206120b6a761b460b48694b073a6536052653264b150b140b1b67184b0b7306120a3b7b6a7637561b460b4b754b073a6536052653264b150b140b1b671)) = box19941_1_gram73_run0 := by decide +kernel

private def box19941_1_gram73_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_1_gram73_run0.bind (run row19941Orientation.signs 29 0x40b6b0a6a07640b5a6b4a0b460b4b064b054a6b3b653506260526532b6a164b063b061b0b630b6a761b460b4b65460526532a6b150b140b164b0))).map Grid.toRows)
private def box19941_1_gram73_run32 : Option (Grid 12) := box19941_1_gram73_run32Rows.map Grid.ofRows
private theorem box19941_1_gram73_run32_eq : (box19941_1_gram73_run0.bind (run row19941Orientation.signs 29 0x40b6b0a6a07640b5a6b4a0b460b4b064b054a6b3b653506260526532b6a164b063b061b0b630b6a761b460b4b65460526532a6b150b140b164b0)) = box19941_1_gram73_run32 := by decide +kernel

private theorem box19941_1_gram73_run : box19941_1_gram71_right.bind (run row19941Orientation.signs 61 0x40b6b0a6a07640b5a6b4a0b460b4b064b054a6b3b653506260526532b6a164b063b061b0b630b6a761b460b4b65460526532a6b150b140b164b0b68063206120b6a761b460b48694b073a6536052653264b150b140b1b67184b0b7306120a3b7b6a7637561b460b4b754b073a6536052653264b150b140b1b671) = box19941_1_gram73_run32 :=
  run_from_eq row19941Orientation.signs 32 29 0x40b6b0a6a07640b5a6b4a0b460b4b064b054a6b3b653506260526532b6a164b063b061b0b630b6a761b460b4b65460526532a6b150b140b164b0b68063206120b6a761b460b48694b073a6536052653264b150b140b1b67184b0b7306120a3b7b6a7637561b460b4b754b073a6536052653264b150b140b1b671 box19941_1_gram73_run0_eq (box19941_1_gram73_run32_eq)

def box19941_1_gram73 : Tree 12 := .close 61 0x40b6b0a6a07640b5a6b4a0b460b4b064b054a6b3b653506260526532b6a164b063b061b0b630b6a761b460b4b65460526532a6b150b140b164b0b68063206120b6a761b460b48694b073a6536052653264b150b140b1b67184b0b7306120a3b7b6a7637561b460b4b754b073a6536052653264b150b140b1b671
private theorem box19941_1_gram73_checked : box19941_1_gram73.checkToFrom row19941Orientation.signs (fun _ => false) box19941_1_gram71_right = true :=
  Tree.checkToFrom_close_eq box19941_1_gram73_run (by decide +kernel)

def box19941_1_gram71 : Tree 12 := .split 58 0x637575b46152653274bab6a7637575b4b754b073a653653274ba637575b4b7546532632074ba75b4b754605250b174ba617575b4b754b07374ba75b4b75474ba71ba75b4b754703174ba75b4b75474ba71ba75b4b75474bab754a34175ba74ba70b4b7544351a05175ba74baa5b4a1b474b154b1 3 11 (-124971006848144) box19941_1_gram72 box19941_1_gram73
private theorem box19941_1_gram71_checked : box19941_1_gram71.checkToFrom row19941Orientation.signs (fun _ => false) box19941_1_gram63_right = true :=
  Tree.checkToFrom_split_eq box19941_1_gram71_run box19941_1_gram71_left_eq box19941_1_gram71_right_eq box19941_1_gram72_checked box19941_1_gram73_checked

def box19941_1_gram63 : Tree 12 := .split 3 0xb251b051b731 4 11 (37896595626460) box19941_1_gram64 box19941_1_gram71
private theorem box19941_1_gram63_checked : box19941_1_gram63.checkToFrom row19941Orientation.signs (fun _ => false) box19941_1_gram62_left = true :=
  Tree.checkToFrom_split_eq box19941_1_gram63_run box19941_1_gram63_left_eq box19941_1_gram63_right_eq box19941_1_gram64_checked box19941_1_gram71_checked

private def box19941_1_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_1_gram62_right.bind (run row19941Orientation.signs 10 0x65326320605250b1b073708181b3b251b051b731))).map Grid.toRows)
private def box19941_1_gram74_run0 : Option (Grid 12) := box19941_1_gram74_run0Rows.map Grid.ofRows
private theorem box19941_1_gram74_run0_eq : (box19941_1_gram62_right.bind (run row19941Orientation.signs 10 0x65326320605250b1b073708181b3b251b051b731)) = box19941_1_gram74_run0 := by decide +kernel

private theorem box19941_1_gram74_run : box19941_1_gram62_right.bind (run row19941Orientation.signs 10 0x65326320605250b1b073708181b3b251b051b731) = box19941_1_gram74_run0 :=
  box19941_1_gram74_run0_eq

private def box19941_1_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_1_gram74_run0 0 0 4 11 (37896595626460) false).map Grid.toRows)
private def box19941_1_gram74_left : Option (Grid 12) := box19941_1_gram74_leftRows.map Grid.ofRows
private theorem box19941_1_gram74_left_eq : splitChild? row19941Orientation.signs box19941_1_gram74_run0 0 0 4 11 (37896595626460) false = box19941_1_gram74_left := by decide +kernel

private def box19941_1_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_1_gram74_run0 0 0 4 11 (37896595626460) true).map Grid.toRows)
private def box19941_1_gram74_right : Option (Grid 12) := box19941_1_gram74_rightRows.map Grid.ofRows
private theorem box19941_1_gram74_right_eq : splitChild? row19941Orientation.signs box19941_1_gram74_run0 0 0 4 11 (37896595626460) true = box19941_1_gram74_right := by decide +kernel

private def box19941_1_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_1_gram74_left.bind (run row19941Orientation.signs 32 0xb421429642b521b5b26592659564b654b2a3a263a6536532954164b063b06370b6a79184b65470b3a653b0516520506260b4b054506264b0b6a760b4b654a6326532b6806320b6a786946052a632b67184b064b06320612060b450b4b0736052b6a770b450b4b073a6537453a2536532b671a341632075b470b474536052435175baa2b5a5b4a1b450b454b1))).map Grid.toRows)
private def box19941_1_gram75_run0 : Option (Grid 12) := box19941_1_gram75_run0Rows.map Grid.ofRows
private theorem box19941_1_gram75_run0_eq : (box19941_1_gram74_left.bind (run row19941Orientation.signs 32 0xb421429642b521b5b26592659564b654b2a3a263a6536532954164b063b06370b6a79184b65470b3a653b0516520506260b4b054506264b0b6a760b4b654a6326532b6806320b6a786946052a632b67184b064b06320612060b450b4b0736052b6a770b450b4b073a6537453a2536532b671a341632075b470b474536052435175baa2b5a5b4a1b450b454b1)) = box19941_1_gram75_run0 := by decide +kernel

private def box19941_1_gram75_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_1_gram75_run0.bind (run row19941Orientation.signs 32 0xb421429642b521b5b26592659564b654b2a3a263a6536532954164b063b06370b6a79184b65470b3a653b0516520506260b4b054506264b0b6a760b4b654a6326532b6806320b6a786946052))).map Grid.toRows)
private def box19941_1_gram75_run32 : Option (Grid 12) := box19941_1_gram75_run32Rows.map Grid.ofRows
private theorem box19941_1_gram75_run32_eq : (box19941_1_gram75_run0.bind (run row19941Orientation.signs 32 0xb421429642b521b5b26592659564b654b2a3a263a6536532954164b063b06370b6a79184b65470b3a653b0516520506260b4b054506264b0b6a760b4b654a6326532b6806320b6a786946052)) = box19941_1_gram75_run32 := by decide +kernel

private def box19941_1_gram75_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_1_gram75_run32.bind (run row19941Orientation.signs 6 0xb421429642b521b5b2659265))).map Grid.toRows)
private def box19941_1_gram75_run64 : Option (Grid 12) := box19941_1_gram75_run64Rows.map Grid.ofRows
private theorem box19941_1_gram75_run64_eq : (box19941_1_gram75_run32.bind (run row19941Orientation.signs 6 0xb421429642b521b5b2659265)) = box19941_1_gram75_run64 := by decide +kernel

private theorem box19941_1_gram75_run : box19941_1_gram74_left.bind (run row19941Orientation.signs 70 0xb421429642b521b5b26592659564b654b2a3a263a6536532954164b063b06370b6a79184b65470b3a653b0516520506260b4b054506264b0b6a760b4b654a6326532b6806320b6a786946052a632b67184b064b06320612060b450b4b0736052b6a770b450b4b073a6537453a2536532b671a341632075b470b474536052435175baa2b5a5b4a1b450b454b1) = box19941_1_gram75_run64 :=
  run_from_eq row19941Orientation.signs 32 38 0xb421429642b521b5b26592659564b654b2a3a263a6536532954164b063b06370b6a79184b65470b3a653b0516520506260b4b054506264b0b6a760b4b654a6326532b6806320b6a786946052a632b67184b064b06320612060b450b4b0736052b6a770b450b4b073a6537453a2536532b671a341632075b470b474536052435175baa2b5a5b4a1b450b454b1 box19941_1_gram75_run0_eq (run_from_eq row19941Orientation.signs 32 6 0xb421429642b521b5b26592659564b654b2a3a263a6536532954164b063b06370b6a79184b65470b3a653b0516520506260b4b054506264b0b6a760b4b654a6326532b6806320b6a786946052 box19941_1_gram75_run32_eq (box19941_1_gram75_run64_eq))

def box19941_1_gram75 : Tree 12 := .close 70 0xb421429642b521b5b26592659564b654b2a3a263a6536532954164b063b06370b6a79184b65470b3a653b0516520506260b4b054506264b0b6a760b4b654a6326532b6806320b6a786946052a632b67184b064b06320612060b450b4b0736052b6a770b450b4b073a6537453a2536532b671a341632075b470b474536052435175baa2b5a5b4a1b450b454b1
private theorem box19941_1_gram75_checked : box19941_1_gram75.checkToFrom row19941Orientation.signs (fun _ => false) box19941_1_gram74_left = true :=
  Tree.checkToFrom_close_eq box19941_1_gram75_run (by decide +kernel)

private def box19941_1_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_1_gram74_right.bind (run row19941Orientation.signs 32 0xb064b054b063b6536053536250626052653265b164b150b1b65161bab6a754b661b5637560b4b754b654b073653264b1b65175baa57661b5a675637575b461b4a632653264b074bab6a7a276637575b4b754a653a25372536532a341637575b470b44351a25174baa5b4a1b454b1))).map Grid.toRows)
private def box19941_1_gram76_run0 : Option (Grid 12) := box19941_1_gram76_run0Rows.map Grid.ofRows
private theorem box19941_1_gram76_run0_eq : (box19941_1_gram74_right.bind (run row19941Orientation.signs 32 0xb064b054b063b6536053536250626052653265b164b150b1b65161bab6a754b661b5637560b4b754b654b073653264b1b65175baa57661b5a675637575b461b4a632653264b074bab6a7a276637575b4b754a653a25372536532a341637575b470b44351a25174baa5b4a1b454b1)) = box19941_1_gram76_run0 := by decide +kernel

private def box19941_1_gram76_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_1_gram76_run0.bind (run row19941Orientation.signs 23 0xb064b054b063b6536053536250626052653265b164b150b1b65161bab6a754b661b5637560b4b754b654b0736532))).map Grid.toRows)
private def box19941_1_gram76_run32 : Option (Grid 12) := box19941_1_gram76_run32Rows.map Grid.ofRows
private theorem box19941_1_gram76_run32_eq : (box19941_1_gram76_run0.bind (run row19941Orientation.signs 23 0xb064b054b063b6536053536250626052653265b164b150b1b65161bab6a754b661b5637560b4b754b654b0736532)) = box19941_1_gram76_run32 := by decide +kernel

private theorem box19941_1_gram76_run : box19941_1_gram74_right.bind (run row19941Orientation.signs 55 0xb064b054b063b6536053536250626052653265b164b150b1b65161bab6a754b661b5637560b4b754b654b073653264b1b65175baa57661b5a675637575b461b4a632653264b074bab6a7a276637575b4b754a653a25372536532a341637575b470b44351a25174baa5b4a1b454b1) = box19941_1_gram76_run32 :=
  run_from_eq row19941Orientation.signs 32 23 0xb064b054b063b6536053536250626052653265b164b150b1b65161bab6a754b661b5637560b4b754b654b073653264b1b65175baa57661b5a675637575b461b4a632653264b074bab6a7a276637575b4b754a653a25372536532a341637575b470b44351a25174baa5b4a1b454b1 box19941_1_gram76_run0_eq (box19941_1_gram76_run32_eq)

def box19941_1_gram76 : Tree 12 := .close 55 0xb064b054b063b6536053536250626052653265b164b150b1b65161bab6a754b661b5637560b4b754b654b073653264b1b65175baa57661b5a675637575b461b4a632653264b074bab6a7a276637575b4b754a653a25372536532a341637575b470b44351a25174baa5b4a1b454b1
private theorem box19941_1_gram76_checked : box19941_1_gram76.checkToFrom row19941Orientation.signs (fun _ => false) box19941_1_gram74_right = true :=
  Tree.checkToFrom_close_eq box19941_1_gram76_run (by decide +kernel)

def box19941_1_gram74 : Tree 12 := .split 10 0x65326320605250b1b073708181b3b251b051b731 4 11 (37896595626460) box19941_1_gram75 box19941_1_gram76
private theorem box19941_1_gram74_checked : box19941_1_gram74.checkToFrom row19941Orientation.signs (fun _ => false) box19941_1_gram62_right = true :=
  Tree.checkToFrom_split_eq box19941_1_gram74_run box19941_1_gram74_left_eq box19941_1_gram74_right_eq box19941_1_gram75_checked box19941_1_gram76_checked

def box19941_1_gram62 : Tree 12 := .split 2 0x817387b3 1 11 (85399659460456) box19941_1_gram63 box19941_1_gram74
private theorem box19941_1_gram62_checked : box19941_1_gram62.checkToFrom row19941Orientation.signs (fun _ => false) box19941_1_gram58_right = true :=
  Tree.checkToFrom_split_eq box19941_1_gram62_run box19941_1_gram62_left_eq box19941_1_gram62_right_eq box19941_1_gram63_checked box19941_1_gram74_checked

def box19941_1_gram58 : Tree 12 := .split 1 0xb341 3 11 (-140790822318833) box19941_1_gram59 box19941_1_gram62
private theorem box19941_1_gram58_checked : box19941_1_gram58.checkToFrom row19941Orientation.signs (fun _ => false) box19941_1_gram57_left = true :=
  Tree.checkToFrom_split_eq box19941_1_gram58_run box19941_1_gram58_left_eq box19941_1_gram58_right_eq box19941_1_gram59_checked box19941_1_gram62_checked

private def box19941_1_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_1_gram57_right.bind (run row19941Orientation.signs 32 0x61a7a17661b5a675a5b475b4a1b471b461b4b654a653653264b154b1b671b471547174bab6a76375a5b475b471b4a674b1746152653264b154b1b671b4715471b74174baa3b7b6a7637575b471b4a674b174b4715471b74174ba75b4b471b74174bab74174bab74174bab74174ba54b1))).map Grid.toRows)
private def box19941_1_gram77_run0 : Option (Grid 12) := box19941_1_gram77_run0Rows.map Grid.ofRows
private theorem box19941_1_gram77_run0_eq : (box19941_1_gram57_right.bind (run row19941Orientation.signs 32 0x61a7a17661b5a675a5b475b4a1b471b461b4b654a653653264b154b1b671b471547174bab6a76375a5b475b471b4a674b1746152653264b154b1b671b4715471b74174baa3b7b6a7637575b471b4a674b174b4715471b74174ba75b4b471b74174bab74174bab74174bab74174ba54b1)) = box19941_1_gram77_run0 := by decide +kernel

private def box19941_1_gram77_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_1_gram77_run0.bind (run row19941Orientation.signs 24 0x61a7a17661b5a675a5b475b4a1b471b461b4b654a653653264b154b1b671b471547174bab6a76375a5b475b471b4a674))).map Grid.toRows)
private def box19941_1_gram77_run32 : Option (Grid 12) := box19941_1_gram77_run32Rows.map Grid.ofRows
private theorem box19941_1_gram77_run32_eq : (box19941_1_gram77_run0.bind (run row19941Orientation.signs 24 0x61a7a17661b5a675a5b475b4a1b471b461b4b654a653653264b154b1b671b471547174bab6a76375a5b475b471b4a674)) = box19941_1_gram77_run32 := by decide +kernel

private theorem box19941_1_gram77_run : box19941_1_gram57_right.bind (run row19941Orientation.signs 56 0x61a7a17661b5a675a5b475b4a1b471b461b4b654a653653264b154b1b671b471547174bab6a76375a5b475b471b4a674b1746152653264b154b1b671b4715471b74174baa3b7b6a7637575b471b4a674b174b4715471b74174ba75b4b471b74174bab74174bab74174bab74174ba54b1) = box19941_1_gram77_run32 :=
  run_from_eq row19941Orientation.signs 32 24 0x61a7a17661b5a675a5b475b4a1b471b461b4b654a653653264b154b1b671b471547174bab6a76375a5b475b471b4a674b1746152653264b154b1b671b4715471b74174baa3b7b6a7637575b471b4a674b174b4715471b74174ba75b4b471b74174bab74174bab74174bab74174ba54b1 box19941_1_gram77_run0_eq (box19941_1_gram77_run32_eq)

def box19941_1_gram77 : Tree 12 := .close 56 0x61a7a17661b5a675a5b475b4a1b471b461b4b654a653653264b154b1b671b471547174bab6a76375a5b475b471b4a674b1746152653264b154b1b671b4715471b74174baa3b7b6a7637575b471b4a674b174b4715471b74174ba75b4b471b74174bab74174bab74174bab74174ba54b1
private theorem box19941_1_gram77_checked : box19941_1_gram77.checkToFrom row19941Orientation.signs (fun _ => false) box19941_1_gram57_right = true :=
  Tree.checkToFrom_close_eq box19941_1_gram77_run (by decide +kernel)

def box19941_1_gram57 : Tree 12 := .split 1 0xb731 4 11 (61648127543458) box19941_1_gram58 box19941_1_gram77
theorem box19941_1_gram57_checked : box19941_1_gram57.checkToFrom row19941Orientation.signs (fun _ => false) box19941_1_gram3_right = true :=
  Tree.checkToFrom_split_eq box19941_1_gram57_run box19941_1_gram57_left_eq box19941_1_gram57_right_eq box19941_1_gram58_checked box19941_1_gram77_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
