module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box12.Bounds

/-! # Gram checks for row 21995 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21995_12_gram346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram316_right.bind (run row21995Orientation.signs 1 0x98b1))).map Grid.toRows)
private def box21995_12_gram346_run0 : Option (Grid 12) := box21995_12_gram346_run0Rows.map Grid.ofRows
private theorem box21995_12_gram346_run0_eq : (box21995_12_gram316_right.bind (run row21995Orientation.signs 1 0x98b1)) = box21995_12_gram346_run0 := by decide +kernel

private theorem box21995_12_gram346_run : box21995_12_gram316_right.bind (run row21995Orientation.signs 1 0x98b1) = box21995_12_gram346_run0 :=
  box21995_12_gram346_run0_eq

private def box21995_12_gram346_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram346_run0 0 0 0 5 (197849766060296) false).map Grid.toRows)
private def box21995_12_gram346_left : Option (Grid 12) := box21995_12_gram346_leftRows.map Grid.ofRows
private theorem box21995_12_gram346_left_eq : splitChild? row21995Orientation.signs box21995_12_gram346_run0 0 0 0 5 (197849766060296) false = box21995_12_gram346_left := by decide +kernel

private def box21995_12_gram346_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram346_run0 0 0 0 5 (197849766060296) true).map Grid.toRows)
private def box21995_12_gram346_right : Option (Grid 12) := box21995_12_gram346_rightRows.map Grid.ofRows
private theorem box21995_12_gram346_right_eq : splitChild? row21995Orientation.signs box21995_12_gram346_run0 0 0 0 5 (197849766060296) true = box21995_12_gram346_right := by decide +kernel

private def box21995_12_gram347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram346_left.bind (run row21995Orientation.signs 7 0x738590838053b251325021505310))).map Grid.toRows)
private def box21995_12_gram347_run0 : Option (Grid 12) := box21995_12_gram347_run0Rows.map Grid.ofRows
private theorem box21995_12_gram347_run0_eq : (box21995_12_gram346_left.bind (run row21995Orientation.signs 7 0x738590838053b251325021505310)) = box21995_12_gram347_run0 := by decide +kernel

private theorem box21995_12_gram347_run : box21995_12_gram346_left.bind (run row21995Orientation.signs 7 0x738590838053b251325021505310) = box21995_12_gram347_run0 :=
  box21995_12_gram347_run0_eq

private def box21995_12_gram347_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram347_run0 0 0 1 11 (131736628715466) false).map Grid.toRows)
private def box21995_12_gram347_left : Option (Grid 12) := box21995_12_gram347_leftRows.map Grid.ofRows
private theorem box21995_12_gram347_left_eq : splitChild? row21995Orientation.signs box21995_12_gram347_run0 0 0 1 11 (131736628715466) false = box21995_12_gram347_left := by decide +kernel

private def box21995_12_gram347_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram347_run0 0 0 1 11 (131736628715466) true).map Grid.toRows)
private def box21995_12_gram347_right : Option (Grid 12) := box21995_12_gram347_rightRows.map Grid.ofRows
private theorem box21995_12_gram347_right_eq : splitChild? row21995Orientation.signs box21995_12_gram347_run0 0 0 1 11 (131736628715466) true = box21995_12_gram347_right := by decide +kernel

private def box21995_12_gram348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram347_left.bind (run row21995Orientation.signs 4 0xa1b991b0b690b051))).map Grid.toRows)
private def box21995_12_gram348_run0 : Option (Grid 12) := box21995_12_gram348_run0Rows.map Grid.ofRows
private theorem box21995_12_gram348_run0_eq : (box21995_12_gram347_left.bind (run row21995Orientation.signs 4 0xa1b991b0b690b051)) = box21995_12_gram348_run0 := by decide +kernel

private theorem box21995_12_gram348_run : box21995_12_gram347_left.bind (run row21995Orientation.signs 4 0xa1b991b0b690b051) = box21995_12_gram348_run0 :=
  box21995_12_gram348_run0_eq

private def box21995_12_gram348_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram348_run0 0 0 0 5 (192479374126124) false).map Grid.toRows)
private def box21995_12_gram348_left : Option (Grid 12) := box21995_12_gram348_leftRows.map Grid.ofRows
private theorem box21995_12_gram348_left_eq : splitChild? row21995Orientation.signs box21995_12_gram348_run0 0 0 0 5 (192479374126124) false = box21995_12_gram348_left := by decide +kernel

private def box21995_12_gram348_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram348_run0 0 0 0 5 (192479374126124) true).map Grid.toRows)
private def box21995_12_gram348_right : Option (Grid 12) := box21995_12_gram348_rightRows.map Grid.ofRows
private theorem box21995_12_gram348_right_eq : splitChild? row21995Orientation.signs box21995_12_gram348_run0 0 0 0 5 (192479374126124) true = box21995_12_gram348_right := by decide +kernel

private def box21995_12_gram349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram348_left.bind (run row21995Orientation.signs 32 0x705275b1b7a1a1b071baa097b7a4a194a094a1647491978194719741a6b061b0b4a0b460946074baa0977194a06460b240919741a6b0b690b460946074ba97b8a09760b240919781b690b4609460b72060b2705275327132a09191b0b6907120321097b8738598b39083b2538053a0b260b27032b351b251b051325021505310))).map Grid.toRows)
private def box21995_12_gram349_run0 : Option (Grid 12) := box21995_12_gram349_run0Rows.map Grid.ofRows
private theorem box21995_12_gram349_run0_eq : (box21995_12_gram348_left.bind (run row21995Orientation.signs 32 0x705275b1b7a1a1b071baa097b7a4a194a094a1647491978194719741a6b061b0b4a0b460946074baa0977194a06460b240919741a6b0b690b460946074ba97b8a09760b240919781b690b4609460b72060b2705275327132a09191b0b6907120321097b8738598b39083b2538053a0b260b27032b351b251b051325021505310)) = box21995_12_gram349_run0 := by decide +kernel

private def box21995_12_gram349_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram349_run0.bind (run row21995Orientation.signs 32 0x705275b1b7a1a1b071baa097b7a4a194a094a1647491978194719741a6b061b0b4a0b460946074baa0977194a06460b240919741a6b0b690b460946074ba97b8))).map Grid.toRows)
private def box21995_12_gram349_run32 : Option (Grid 12) := box21995_12_gram349_run32Rows.map Grid.ofRows
private theorem box21995_12_gram349_run32_eq : (box21995_12_gram349_run0.bind (run row21995Orientation.signs 32 0x705275b1b7a1a1b071baa097b7a4a194a094a1647491978194719741a6b061b0b4a0b460946074baa0977194a06460b240919741a6b0b690b460946074ba97b8)) = box21995_12_gram349_run32 := by decide +kernel

private theorem box21995_12_gram349_run : box21995_12_gram348_left.bind (run row21995Orientation.signs 64 0x705275b1b7a1a1b071baa097b7a4a194a094a1647491978194719741a6b061b0b4a0b460946074baa0977194a06460b240919741a6b0b690b460946074ba97b8a09760b240919781b690b4609460b72060b2705275327132a09191b0b6907120321097b8738598b39083b2538053a0b260b27032b351b251b051325021505310) = box21995_12_gram349_run32 :=
  run_from_eq row21995Orientation.signs 32 32 0x705275b1b7a1a1b071baa097b7a4a194a094a1647491978194719741a6b061b0b4a0b460946074baa0977194a06460b240919741a6b0b690b460946074ba97b8a09760b240919781b690b4609460b72060b2705275327132a09191b0b6907120321097b8738598b39083b2538053a0b260b27032b351b251b051325021505310 box21995_12_gram349_run0_eq (box21995_12_gram349_run32_eq)

def box21995_12_gram349 : Tree 12 := .close 64 0x705275b1b7a1a1b071baa097b7a4a194a094a1647491978194719741a6b061b0b4a0b460946074baa0977194a06460b240919741a6b0b690b460946074ba97b8a09760b240919781b690b4609460b72060b2705275327132a09191b0b6907120321097b8738598b39083b2538053a0b260b27032b351b251b051325021505310
private theorem box21995_12_gram349_checked : box21995_12_gram349.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram348_left = true :=
  Tree.checkToFrom_close_eq box21995_12_gram349_run (by decide +kernel)

private def box21995_12_gram350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram348_right.bind (run row21995Orientation.signs 32 0xb175b7a471a4a194a174749197819741b4a094a0a190b460946074baa197a0977194a094a064a091409197819741b460946074ba7194a16460b24091a6b061b0b690b4609460b72074baa09760b27052753240919781b690b4609460b720738560b2705275327132a091409191b0b69094607120321097b8738598b39083b2538053a0b260b27032b351b251b051325021505310))).map Grid.toRows)
private def box21995_12_gram350_run0 : Option (Grid 12) := box21995_12_gram350_run0Rows.map Grid.ofRows
private theorem box21995_12_gram350_run0_eq : (box21995_12_gram348_right.bind (run row21995Orientation.signs 32 0xb175b7a471a4a194a174749197819741b4a094a0a190b460946074baa197a0977194a094a064a091409197819741b460946074ba7194a16460b24091a6b061b0b690b4609460b72074baa09760b27052753240919781b690b4609460b720738560b2705275327132a091409191b0b69094607120321097b8738598b39083b2538053a0b260b27032b351b251b051325021505310)) = box21995_12_gram350_run0 := by decide +kernel

private def box21995_12_gram350_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram350_run0.bind (run row21995Orientation.signs 32 0xb175b7a471a4a194a174749197819741b4a094a0a190b460946074baa197a0977194a094a064a091409197819741b460946074ba7194a16460b24091a6b061b0b690b4609460b72074baa09760b2705275324091))).map Grid.toRows)
private def box21995_12_gram350_run32 : Option (Grid 12) := box21995_12_gram350_run32Rows.map Grid.ofRows
private theorem box21995_12_gram350_run32_eq : (box21995_12_gram350_run0.bind (run row21995Orientation.signs 32 0xb175b7a471a4a194a174749197819741b4a094a0a190b460946074baa197a0977194a094a064a091409197819741b460946074ba7194a16460b24091a6b061b0b690b4609460b72074baa09760b2705275324091)) = box21995_12_gram350_run32 := by decide +kernel

private def box21995_12_gram350_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram350_run32.bind (run row21995Orientation.signs 10 0xb175b7a471a4a194a174749197819741b4a094a0))).map Grid.toRows)
private def box21995_12_gram350_run64 : Option (Grid 12) := box21995_12_gram350_run64Rows.map Grid.ofRows
private theorem box21995_12_gram350_run64_eq : (box21995_12_gram350_run32.bind (run row21995Orientation.signs 10 0xb175b7a471a4a194a174749197819741b4a094a0)) = box21995_12_gram350_run64 := by decide +kernel

private theorem box21995_12_gram350_run : box21995_12_gram348_right.bind (run row21995Orientation.signs 74 0xb175b7a471a4a194a174749197819741b4a094a0a190b460946074baa197a0977194a094a064a091409197819741b460946074ba7194a16460b24091a6b061b0b690b4609460b72074baa09760b27052753240919781b690b4609460b720738560b2705275327132a091409191b0b69094607120321097b8738598b39083b2538053a0b260b27032b351b251b051325021505310) = box21995_12_gram350_run64 :=
  run_from_eq row21995Orientation.signs 32 42 0xb175b7a471a4a194a174749197819741b4a094a0a190b460946074baa197a0977194a094a064a091409197819741b460946074ba7194a16460b24091a6b061b0b690b4609460b72074baa09760b27052753240919781b690b4609460b720738560b2705275327132a091409191b0b69094607120321097b8738598b39083b2538053a0b260b27032b351b251b051325021505310 box21995_12_gram350_run0_eq (run_from_eq row21995Orientation.signs 32 10 0xb175b7a471a4a194a174749197819741b4a094a0a190b460946074baa197a0977194a094a064a091409197819741b460946074ba7194a16460b24091a6b061b0b690b4609460b72074baa09760b2705275324091 box21995_12_gram350_run32_eq (box21995_12_gram350_run64_eq))

def box21995_12_gram350 : Tree 12 := .close 74 0xb175b7a471a4a194a174749197819741b4a094a0a190b460946074baa197a0977194a094a064a091409197819741b460946074ba7194a16460b24091a6b061b0b690b4609460b72074baa09760b27052753240919781b690b4609460b720738560b2705275327132a091409191b0b69094607120321097b8738598b39083b2538053a0b260b27032b351b251b051325021505310
private theorem box21995_12_gram350_checked : box21995_12_gram350.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram348_right = true :=
  Tree.checkToFrom_close_eq box21995_12_gram350_run (by decide +kernel)

def box21995_12_gram348 : Tree 12 := .split 4 0xa1b991b0b690b051 0 5 (192479374126124) box21995_12_gram349 box21995_12_gram350
private theorem box21995_12_gram348_checked : box21995_12_gram348.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram347_left = true :=
  Tree.checkToFrom_split_eq box21995_12_gram348_run box21995_12_gram348_left_eq box21995_12_gram348_right_eq box21995_12_gram349_checked box21995_12_gram350_checked

private def box21995_12_gram351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram347_right.bind (run row21995Orientation.signs 10 0x60b2b69060b2b690a1b991b0b253a0b2b351b051))).map Grid.toRows)
private def box21995_12_gram351_run0 : Option (Grid 12) := box21995_12_gram351_run0Rows.map Grid.ofRows
private theorem box21995_12_gram351_run0_eq : (box21995_12_gram347_right.bind (run row21995Orientation.signs 10 0x60b2b69060b2b690a1b991b0b253a0b2b351b051)) = box21995_12_gram351_run0 := by decide +kernel

private theorem box21995_12_gram351_run : box21995_12_gram347_right.bind (run row21995Orientation.signs 10 0x60b2b69060b2b690a1b991b0b253a0b2b351b051) = box21995_12_gram351_run0 :=
  box21995_12_gram351_run0_eq

private def box21995_12_gram351_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram351_run0 0 0 0 5 (192479374126124) false).map Grid.toRows)
private def box21995_12_gram351_left : Option (Grid 12) := box21995_12_gram351_leftRows.map Grid.ofRows
private theorem box21995_12_gram351_left_eq : splitChild? row21995Orientation.signs box21995_12_gram351_run0 0 0 0 5 (192479374126124) false = box21995_12_gram351_left := by decide +kernel

private def box21995_12_gram351_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram351_run0 0 0 0 5 (192479374126124) true).map Grid.toRows)
private def box21995_12_gram351_right : Option (Grid 12) := box21995_12_gram351_rightRows.map Grid.ofRows
private theorem box21995_12_gram351_right_eq : splitChild? row21995Orientation.signs box21995_12_gram351_run0 0 0 0 5 (192479374126124) true = box21995_12_gram351_right := by decide +kernel

private def box21995_12_gram352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram351_left.bind (run row21995Orientation.signs 32 0xa9719741946074ba71baa194a16460b24091a6b061b0b690b4609460b720a09760b270527532a0914091978191b0b69094607120321097b8738598b39083b253805360b27132703290b1b351b251b051325021505310))).map Grid.toRows)
private def box21995_12_gram352_run0 : Option (Grid 12) := box21995_12_gram352_run0Rows.map Grid.ofRows
private theorem box21995_12_gram352_run0_eq : (box21995_12_gram351_left.bind (run row21995Orientation.signs 32 0xa9719741946074ba71baa194a16460b24091a6b061b0b690b4609460b720a09760b270527532a0914091978191b0b69094607120321097b8738598b39083b253805360b27132703290b1b351b251b051325021505310)) = box21995_12_gram352_run0 := by decide +kernel

private def box21995_12_gram352_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram352_run0.bind (run row21995Orientation.signs 11 0xa9719741946074ba71baa194a16460b24091a6b061b0))).map Grid.toRows)
private def box21995_12_gram352_run32 : Option (Grid 12) := box21995_12_gram352_run32Rows.map Grid.ofRows
private theorem box21995_12_gram352_run32_eq : (box21995_12_gram352_run0.bind (run row21995Orientation.signs 11 0xa9719741946074ba71baa194a16460b24091a6b061b0)) = box21995_12_gram352_run32 := by decide +kernel

private theorem box21995_12_gram352_run : box21995_12_gram351_left.bind (run row21995Orientation.signs 43 0xa9719741946074ba71baa194a16460b24091a6b061b0b690b4609460b720a09760b270527532a0914091978191b0b69094607120321097b8738598b39083b253805360b27132703290b1b351b251b051325021505310) = box21995_12_gram352_run32 :=
  run_from_eq row21995Orientation.signs 32 11 0xa9719741946074ba71baa194a16460b24091a6b061b0b690b4609460b720a09760b270527532a0914091978191b0b69094607120321097b8738598b39083b253805360b27132703290b1b351b251b051325021505310 box21995_12_gram352_run0_eq (box21995_12_gram352_run32_eq)

def box21995_12_gram352 : Tree 12 := .close 43 0xa9719741946074ba71baa194a16460b24091a6b061b0b690b4609460b720a09760b270527532a0914091978191b0b69094607120321097b8738598b39083b253805360b27132703290b1b351b251b051325021505310
private theorem box21995_12_gram352_checked : box21995_12_gram352.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram351_left = true :=
  Tree.checkToFrom_close_eq box21995_12_gram352_run (by decide +kernel)

private def box21995_12_gram353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram351_right.bind (run row21995Orientation.signs 32 0xa9719741946074ba71ba97b8a194a16460b24091a6b061b0b690b4609460b720a09760b270527532a0914091978191b0b69094607120321097b8738598b39083b253805360b2753271327032b351b251b051b690325021505310))).map Grid.toRows)
private def box21995_12_gram353_run0 : Option (Grid 12) := box21995_12_gram353_run0Rows.map Grid.ofRows
private theorem box21995_12_gram353_run0_eq : (box21995_12_gram351_right.bind (run row21995Orientation.signs 32 0xa9719741946074ba71ba97b8a194a16460b24091a6b061b0b690b4609460b720a09760b270527532a0914091978191b0b69094607120321097b8738598b39083b253805360b2753271327032b351b251b051b690325021505310)) = box21995_12_gram353_run0 := by decide +kernel

private def box21995_12_gram353_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram353_run0.bind (run row21995Orientation.signs 13 0xa9719741946074ba71ba97b8a194a16460b24091a6b061b0b690))).map Grid.toRows)
private def box21995_12_gram353_run32 : Option (Grid 12) := box21995_12_gram353_run32Rows.map Grid.ofRows
private theorem box21995_12_gram353_run32_eq : (box21995_12_gram353_run0.bind (run row21995Orientation.signs 13 0xa9719741946074ba71ba97b8a194a16460b24091a6b061b0b690)) = box21995_12_gram353_run32 := by decide +kernel

private theorem box21995_12_gram353_run : box21995_12_gram351_right.bind (run row21995Orientation.signs 45 0xa9719741946074ba71ba97b8a194a16460b24091a6b061b0b690b4609460b720a09760b270527532a0914091978191b0b69094607120321097b8738598b39083b253805360b2753271327032b351b251b051b690325021505310) = box21995_12_gram353_run32 :=
  run_from_eq row21995Orientation.signs 32 13 0xa9719741946074ba71ba97b8a194a16460b24091a6b061b0b690b4609460b720a09760b270527532a0914091978191b0b69094607120321097b8738598b39083b253805360b2753271327032b351b251b051b690325021505310 box21995_12_gram353_run0_eq (box21995_12_gram353_run32_eq)

def box21995_12_gram353 : Tree 12 := .close 45 0xa9719741946074ba71ba97b8a194a16460b24091a6b061b0b690b4609460b720a09760b270527532a0914091978191b0b69094607120321097b8738598b39083b253805360b2753271327032b351b251b051b690325021505310
private theorem box21995_12_gram353_checked : box21995_12_gram353.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram351_right = true :=
  Tree.checkToFrom_close_eq box21995_12_gram353_run (by decide +kernel)

def box21995_12_gram351 : Tree 12 := .split 10 0x60b2b69060b2b690a1b991b0b253a0b2b351b051 0 5 (192479374126124) box21995_12_gram352 box21995_12_gram353
private theorem box21995_12_gram351_checked : box21995_12_gram351.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram347_right = true :=
  Tree.checkToFrom_split_eq box21995_12_gram351_run box21995_12_gram351_left_eq box21995_12_gram351_right_eq box21995_12_gram352_checked box21995_12_gram353_checked

def box21995_12_gram347 : Tree 12 := .split 7 0x738590838053b251325021505310 1 11 (131736628715466) box21995_12_gram348 box21995_12_gram351
private theorem box21995_12_gram347_checked : box21995_12_gram347.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram346_left = true :=
  Tree.checkToFrom_split_eq box21995_12_gram347_run box21995_12_gram347_left_eq box21995_12_gram347_right_eq box21995_12_gram348_checked box21995_12_gram351_checked

private def box21995_12_gram354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram346_right.bind (run row21995Orientation.signs 5 0x73858053325021505310))).map Grid.toRows)
private def box21995_12_gram354_run0 : Option (Grid 12) := box21995_12_gram354_run0Rows.map Grid.ofRows
private theorem box21995_12_gram354_run0_eq : (box21995_12_gram346_right.bind (run row21995Orientation.signs 5 0x73858053325021505310)) = box21995_12_gram354_run0 := by decide +kernel

private theorem box21995_12_gram354_run : box21995_12_gram346_right.bind (run row21995Orientation.signs 5 0x73858053325021505310) = box21995_12_gram354_run0 :=
  box21995_12_gram354_run0_eq

private def box21995_12_gram354_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram354_run0 0 0 1 11 (131736628715466) false).map Grid.toRows)
private def box21995_12_gram354_left : Option (Grid 12) := box21995_12_gram354_leftRows.map Grid.ofRows
private theorem box21995_12_gram354_left_eq : splitChild? row21995Orientation.signs box21995_12_gram354_run0 0 0 1 11 (131736628715466) false = box21995_12_gram354_left := by decide +kernel

private def box21995_12_gram354_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram354_run0 0 0 1 11 (131736628715466) true).map Grid.toRows)
private def box21995_12_gram354_right : Option (Grid 12) := box21995_12_gram354_rightRows.map Grid.ofRows
private theorem box21995_12_gram354_right_eq : splitChild? row21995Orientation.signs box21995_12_gram354_run0 0 0 1 11 (131736628715466) true = box21995_12_gram354_right := by decide +kernel

private def box21995_12_gram355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram354_left.bind (run row21995Orientation.signs 11 0xb690a1b960b291b0b690908380b3b253b351b251b051))).map Grid.toRows)
private def box21995_12_gram355_run0 : Option (Grid 12) := box21995_12_gram355_run0Rows.map Grid.ofRows
private theorem box21995_12_gram355_run0_eq : (box21995_12_gram354_left.bind (run row21995Orientation.signs 11 0xb690a1b960b291b0b690908380b3b253b351b251b051)) = box21995_12_gram355_run0 := by decide +kernel

private theorem box21995_12_gram355_run : box21995_12_gram354_left.bind (run row21995Orientation.signs 11 0xb690a1b960b291b0b690908380b3b253b351b251b051) = box21995_12_gram355_run0 :=
  box21995_12_gram355_run0_eq

private def box21995_12_gram355_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram355_run0 0 0 0 5 (203220157994468) false).map Grid.toRows)
private def box21995_12_gram355_left : Option (Grid 12) := box21995_12_gram355_leftRows.map Grid.ofRows
private theorem box21995_12_gram355_left_eq : splitChild? row21995Orientation.signs box21995_12_gram355_run0 0 0 0 5 (203220157994468) false = box21995_12_gram355_left := by decide +kernel

private def box21995_12_gram355_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram355_run0 0 0 0 5 (203220157994468) true).map Grid.toRows)
private def box21995_12_gram355_right : Option (Grid 12) := box21995_12_gram355_rightRows.map Grid.ofRows
private theorem box21995_12_gram355_right_eq : splitChild? row21995Orientation.signs box21995_12_gram355_run0 0 0 0 5 (203220157994468) true = box21995_12_gram355_right := by decide +kernel

private def box21995_12_gram356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram355_left.bind (run row21995Orientation.signs 32 0xb7a1b75171baa187b7a471a4a194a164a89374919781a3b0a690b4609460b72074ba70a9a0977194a094a09140919781b690b4609460b72074baa16460b2705275327132409161b0b690a690b4609460b720a1b9a097738560b270527532a0914091978191b0b690946071203210a3b9a0b997b8738598b39083b753b25381538053a0b260b2753271327032b351b251b051325021505310))).map Grid.toRows)
private def box21995_12_gram356_run0 : Option (Grid 12) := box21995_12_gram356_run0Rows.map Grid.ofRows
private theorem box21995_12_gram356_run0_eq : (box21995_12_gram355_left.bind (run row21995Orientation.signs 32 0xb7a1b75171baa187b7a471a4a194a164a89374919781a3b0a690b4609460b72074ba70a9a0977194a094a09140919781b690b4609460b72074baa16460b2705275327132409161b0b690a690b4609460b720a1b9a097738560b270527532a0914091978191b0b690946071203210a3b9a0b997b8738598b39083b753b25381538053a0b260b2753271327032b351b251b051325021505310)) = box21995_12_gram356_run0 := by decide +kernel

private def box21995_12_gram356_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram356_run0.bind (run row21995Orientation.signs 32 0xb7a1b75171baa187b7a471a4a194a164a89374919781a3b0a690b4609460b72074ba70a9a0977194a094a09140919781b690b4609460b72074baa16460b2705275327132409161b0b690a690b4609460b720a1b9a0977385))).map Grid.toRows)
private def box21995_12_gram356_run32 : Option (Grid 12) := box21995_12_gram356_run32Rows.map Grid.ofRows
private theorem box21995_12_gram356_run32_eq : (box21995_12_gram356_run0.bind (run row21995Orientation.signs 32 0xb7a1b75171baa187b7a471a4a194a164a89374919781a3b0a690b4609460b72074ba70a9a0977194a094a09140919781b690b4609460b72074baa16460b2705275327132409161b0b690a690b4609460b720a1b9a0977385)) = box21995_12_gram356_run32 := by decide +kernel

private def box21995_12_gram356_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram356_run32.bind (run row21995Orientation.signs 12 0xb7a1b75171baa187b7a471a4a194a164a89374919781a3b0))).map Grid.toRows)
private def box21995_12_gram356_run64 : Option (Grid 12) := box21995_12_gram356_run64Rows.map Grid.ofRows
private theorem box21995_12_gram356_run64_eq : (box21995_12_gram356_run32.bind (run row21995Orientation.signs 12 0xb7a1b75171baa187b7a471a4a194a164a89374919781a3b0)) = box21995_12_gram356_run64 := by decide +kernel

private theorem box21995_12_gram356_run : box21995_12_gram355_left.bind (run row21995Orientation.signs 76 0xb7a1b75171baa187b7a471a4a194a164a89374919781a3b0a690b4609460b72074ba70a9a0977194a094a09140919781b690b4609460b72074baa16460b2705275327132409161b0b690a690b4609460b720a1b9a097738560b270527532a0914091978191b0b690946071203210a3b9a0b997b8738598b39083b753b25381538053a0b260b2753271327032b351b251b051325021505310) = box21995_12_gram356_run64 :=
  run_from_eq row21995Orientation.signs 32 44 0xb7a1b75171baa187b7a471a4a194a164a89374919781a3b0a690b4609460b72074ba70a9a0977194a094a09140919781b690b4609460b72074baa16460b2705275327132409161b0b690a690b4609460b720a1b9a097738560b270527532a0914091978191b0b690946071203210a3b9a0b997b8738598b39083b753b25381538053a0b260b2753271327032b351b251b051325021505310 box21995_12_gram356_run0_eq (run_from_eq row21995Orientation.signs 32 12 0xb7a1b75171baa187b7a471a4a194a164a89374919781a3b0a690b4609460b72074ba70a9a0977194a094a09140919781b690b4609460b72074baa16460b2705275327132409161b0b690a690b4609460b720a1b9a0977385 box21995_12_gram356_run32_eq (box21995_12_gram356_run64_eq))

def box21995_12_gram356 : Tree 12 := .close 76 0xb7a1b75171baa187b7a471a4a194a164a89374919781a3b0a690b4609460b72074ba70a9a0977194a094a09140919781b690b4609460b72074baa16460b2705275327132409161b0b690a690b4609460b720a1b9a097738560b270527532a0914091978191b0b690946071203210a3b9a0b997b8738598b39083b753b25381538053a0b260b2753271327032b351b251b051325021505310
private theorem box21995_12_gram356_checked : box21995_12_gram356.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram355_left = true :=
  Tree.checkToFrom_close_eq box21995_12_gram356_run (by decide +kernel)

private def box21995_12_gram357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram355_right.bind (run row21995Orientation.signs 32 0xb7a1b7919781b75171baa1b9a194a164b732a69094609083815361b260b2a091409191b0b6909460b72071203210a0b9738585b380b39083b2538053a0b260b275327032b351b251b051325021505310))).map Grid.toRows)
private def box21995_12_gram357_run0 : Option (Grid 12) := box21995_12_gram357_run0Rows.map Grid.ofRows
private theorem box21995_12_gram357_run0_eq : (box21995_12_gram355_right.bind (run row21995Orientation.signs 32 0xb7a1b7919781b75171baa1b9a194a164b732a69094609083815361b260b2a091409191b0b6909460b72071203210a0b9738585b380b39083b2538053a0b260b275327032b351b251b051325021505310)) = box21995_12_gram357_run0 := by decide +kernel

private def box21995_12_gram357_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram357_run0.bind (run row21995Orientation.signs 8 0xb7a1b7919781b75171baa1b9a194a164))).map Grid.toRows)
private def box21995_12_gram357_run32 : Option (Grid 12) := box21995_12_gram357_run32Rows.map Grid.ofRows
private theorem box21995_12_gram357_run32_eq : (box21995_12_gram357_run0.bind (run row21995Orientation.signs 8 0xb7a1b7919781b75171baa1b9a194a164)) = box21995_12_gram357_run32 := by decide +kernel

private theorem box21995_12_gram357_run : box21995_12_gram355_right.bind (run row21995Orientation.signs 40 0xb7a1b7919781b75171baa1b9a194a164b732a69094609083815361b260b2a091409191b0b6909460b72071203210a0b9738585b380b39083b2538053a0b260b275327032b351b251b051325021505310) = box21995_12_gram357_run32 :=
  run_from_eq row21995Orientation.signs 32 8 0xb7a1b7919781b75171baa1b9a194a164b732a69094609083815361b260b2a091409191b0b6909460b72071203210a0b9738585b380b39083b2538053a0b260b275327032b351b251b051325021505310 box21995_12_gram357_run0_eq (box21995_12_gram357_run32_eq)

def box21995_12_gram357 : Tree 12 := .close 40 0xb7a1b7919781b75171baa1b9a194a164b732a69094609083815361b260b2a091409191b0b6909460b72071203210a0b9738585b380b39083b2538053a0b260b275327032b351b251b051325021505310
private theorem box21995_12_gram357_checked : box21995_12_gram357.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram355_right = true :=
  Tree.checkToFrom_close_eq box21995_12_gram357_run (by decide +kernel)

def box21995_12_gram355 : Tree 12 := .split 11 0xb690a1b960b291b0b690908380b3b253b351b251b051 0 5 (203220157994468) box21995_12_gram356 box21995_12_gram357
private theorem box21995_12_gram355_checked : box21995_12_gram355.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram354_left = true :=
  Tree.checkToFrom_split_eq box21995_12_gram355_run box21995_12_gram355_left_eq box21995_12_gram355_right_eq box21995_12_gram356_checked box21995_12_gram357_checked

private def box21995_12_gram358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram354_right.bind (run row21995Orientation.signs 19 0x4091b690946060b24091b690946060b2b690a1b960b291b0b690908380b3b253b351b251b051))).map Grid.toRows)
private def box21995_12_gram358_run0 : Option (Grid 12) := box21995_12_gram358_run0Rows.map Grid.ofRows
private theorem box21995_12_gram358_run0_eq : (box21995_12_gram354_right.bind (run row21995Orientation.signs 19 0x4091b690946060b24091b690946060b2b690a1b960b291b0b690908380b3b253b351b251b051)) = box21995_12_gram358_run0 := by decide +kernel

private theorem box21995_12_gram358_run : box21995_12_gram354_right.bind (run row21995Orientation.signs 19 0x4091b690946060b24091b690946060b2b690a1b960b291b0b690908380b3b253b351b251b051) = box21995_12_gram358_run0 :=
  box21995_12_gram358_run0_eq

private def box21995_12_gram358_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram358_run0 0 0 0 5 (203220157994468) false).map Grid.toRows)
private def box21995_12_gram358_left : Option (Grid 12) := box21995_12_gram358_leftRows.map Grid.ofRows
private theorem box21995_12_gram358_left_eq : splitChild? row21995Orientation.signs box21995_12_gram358_run0 0 0 0 5 (203220157994468) false = box21995_12_gram358_left := by decide +kernel

private def box21995_12_gram358_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram358_run0 0 0 0 5 (203220157994468) true).map Grid.toRows)
private def box21995_12_gram358_right : Option (Grid 12) := box21995_12_gram358_rightRows.map Grid.ofRows
private theorem box21995_12_gram358_right_eq : splitChild? row21995Orientation.signs box21995_12_gram358_run0 0 0 0 5 (203220157994468) true = box21995_12_gram358_right := by decide +kernel

private def box21995_12_gram359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram358_left.bind (run row21995Orientation.signs 32 0xa971974174ba71baa194a164978161b0b690a690b4609460b72060b2705275327132a091409191b0b690946071203210a0b997b89083b753b2538053a0b260b270324091b351b251b0519460325021505310))).map Grid.toRows)
private def box21995_12_gram359_run0 : Option (Grid 12) := box21995_12_gram359_run0Rows.map Grid.ofRows
private theorem box21995_12_gram359_run0_eq : (box21995_12_gram358_left.bind (run row21995Orientation.signs 32 0xa971974174ba71baa194a164978161b0b690a690b4609460b72060b2705275327132a091409191b0b690946071203210a0b997b89083b753b2538053a0b260b270324091b351b251b0519460325021505310)) = box21995_12_gram359_run0 := by decide +kernel

private def box21995_12_gram359_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram359_run0.bind (run row21995Orientation.signs 9 0xa971974174ba71baa194a164978161b0b690))).map Grid.toRows)
private def box21995_12_gram359_run32 : Option (Grid 12) := box21995_12_gram359_run32Rows.map Grid.ofRows
private theorem box21995_12_gram359_run32_eq : (box21995_12_gram359_run0.bind (run row21995Orientation.signs 9 0xa971974174ba71baa194a164978161b0b690)) = box21995_12_gram359_run32 := by decide +kernel

private theorem box21995_12_gram359_run : box21995_12_gram358_left.bind (run row21995Orientation.signs 41 0xa971974174ba71baa194a164978161b0b690a690b4609460b72060b2705275327132a091409191b0b690946071203210a0b997b89083b753b2538053a0b260b270324091b351b251b0519460325021505310) = box21995_12_gram359_run32 :=
  run_from_eq row21995Orientation.signs 32 9 0xa971974174ba71baa194a164978161b0b690a690b4609460b72060b2705275327132a091409191b0b690946071203210a0b997b89083b753b2538053a0b260b270324091b351b251b0519460325021505310 box21995_12_gram359_run0_eq (box21995_12_gram359_run32_eq)

def box21995_12_gram359 : Tree 12 := .close 41 0xa971974174ba71baa194a164978161b0b690a690b4609460b72060b2705275327132a091409191b0b690946071203210a0b997b89083b753b2538053a0b260b270324091b351b251b0519460325021505310
private theorem box21995_12_gram359_checked : box21995_12_gram359.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram358_left = true :=
  Tree.checkToFrom_close_eq box21995_12_gram359_run (by decide +kernel)

private def box21995_12_gram360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram358_right.bind (run row21995Orientation.signs 32 0xa096a97597a4a594a0949754a5b354b174914091a9b0a3b091b0b4a094a0b490a9609460a640951074ba97b8a097a094908360b2a0b1a0914091978191b0b690b4909460b7207120a3b997b898b380b39083b753b25381538053a0b260b2713270324091b351b251b0519460325021505310))).map Grid.toRows)
private def box21995_12_gram360_run0 : Option (Grid 12) := box21995_12_gram360_run0Rows.map Grid.ofRows
private theorem box21995_12_gram360_run0_eq : (box21995_12_gram358_right.bind (run row21995Orientation.signs 32 0xa096a97597a4a594a0949754a5b354b174914091a9b0a3b091b0b4a094a0b490a9609460a640951074ba97b8a097a094908360b2a0b1a0914091978191b0b690b4909460b7207120a3b997b898b380b39083b753b25381538053a0b260b2713270324091b351b251b0519460325021505310)) = box21995_12_gram360_run0 := by decide +kernel

private def box21995_12_gram360_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram360_run0.bind (run row21995Orientation.signs 25 0xa096a97597a4a594a0949754a5b354b174914091a9b0a3b091b0b4a094a0b490a9609460a640951074ba97b8a097a0949083))).map Grid.toRows)
private def box21995_12_gram360_run32 : Option (Grid 12) := box21995_12_gram360_run32Rows.map Grid.ofRows
private theorem box21995_12_gram360_run32_eq : (box21995_12_gram360_run0.bind (run row21995Orientation.signs 25 0xa096a97597a4a594a0949754a5b354b174914091a9b0a3b091b0b4a094a0b490a9609460a640951074ba97b8a097a0949083)) = box21995_12_gram360_run32 := by decide +kernel

private theorem box21995_12_gram360_run : box21995_12_gram358_right.bind (run row21995Orientation.signs 57 0xa096a97597a4a594a0949754a5b354b174914091a9b0a3b091b0b4a094a0b490a9609460a640951074ba97b8a097a094908360b2a0b1a0914091978191b0b690b4909460b7207120a3b997b898b380b39083b753b25381538053a0b260b2713270324091b351b251b0519460325021505310) = box21995_12_gram360_run32 :=
  run_from_eq row21995Orientation.signs 32 25 0xa096a97597a4a594a0949754a5b354b174914091a9b0a3b091b0b4a094a0b490a9609460a640951074ba97b8a097a094908360b2a0b1a0914091978191b0b690b4909460b7207120a3b997b898b380b39083b753b25381538053a0b260b2713270324091b351b251b0519460325021505310 box21995_12_gram360_run0_eq (box21995_12_gram360_run32_eq)

def box21995_12_gram360 : Tree 12 := .close 57 0xa096a97597a4a594a0949754a5b354b174914091a9b0a3b091b0b4a094a0b490a9609460a640951074ba97b8a097a094908360b2a0b1a0914091978191b0b690b4909460b7207120a3b997b898b380b39083b753b25381538053a0b260b2713270324091b351b251b0519460325021505310
private theorem box21995_12_gram360_checked : box21995_12_gram360.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram358_right = true :=
  Tree.checkToFrom_close_eq box21995_12_gram360_run (by decide +kernel)

def box21995_12_gram358 : Tree 12 := .split 19 0x4091b690946060b24091b690946060b2b690a1b960b291b0b690908380b3b253b351b251b051 0 5 (203220157994468) box21995_12_gram359 box21995_12_gram360
private theorem box21995_12_gram358_checked : box21995_12_gram358.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram354_right = true :=
  Tree.checkToFrom_split_eq box21995_12_gram358_run box21995_12_gram358_left_eq box21995_12_gram358_right_eq box21995_12_gram359_checked box21995_12_gram360_checked

def box21995_12_gram354 : Tree 12 := .split 5 0x73858053325021505310 1 11 (131736628715466) box21995_12_gram355 box21995_12_gram358
private theorem box21995_12_gram354_checked : box21995_12_gram354.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram346_right = true :=
  Tree.checkToFrom_split_eq box21995_12_gram354_run box21995_12_gram354_left_eq box21995_12_gram354_right_eq box21995_12_gram355_checked box21995_12_gram358_checked

def box21995_12_gram346 : Tree 12 := .split 1 0x98b1 0 5 (197849766060296) box21995_12_gram347 box21995_12_gram354
theorem box21995_12_gram346_checked : box21995_12_gram346.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram316_right = true :=
  Tree.checkToFrom_split_eq box21995_12_gram346_run box21995_12_gram346_left_eq box21995_12_gram346_right_eq box21995_12_gram347_checked box21995_12_gram354_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
