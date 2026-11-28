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
private def box21995_12_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram288_right.bind (run row21995Orientation.signs 8 0xa1b998b391b0b690a0b2b351b251b051))).map Grid.toRows)
private def box21995_12_gram296_run0 : Option (Grid 12) := box21995_12_gram296_run0Rows.map Grid.ofRows
private theorem box21995_12_gram296_run0_eq : (box21995_12_gram288_right.bind (run row21995Orientation.signs 8 0xa1b998b391b0b690a0b2b351b251b051)) = box21995_12_gram296_run0 := by decide +kernel

private theorem box21995_12_gram296_run : box21995_12_gram288_right.bind (run row21995Orientation.signs 8 0xa1b998b391b0b690a0b2b351b251b051) = box21995_12_gram296_run0 :=
  box21995_12_gram296_run0_eq

private def box21995_12_gram296_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram296_run0 0 0 0 5 (181738590257781) false).map Grid.toRows)
private def box21995_12_gram296_left : Option (Grid 12) := box21995_12_gram296_leftRows.map Grid.ofRows
private theorem box21995_12_gram296_left_eq : splitChild? row21995Orientation.signs box21995_12_gram296_run0 0 0 0 5 (181738590257781) false = box21995_12_gram296_left := by decide +kernel

private def box21995_12_gram296_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram296_run0 0 0 0 5 (181738590257781) true).map Grid.toRows)
private def box21995_12_gram296_right : Option (Grid 12) := box21995_12_gram296_rightRows.map Grid.ofRows
private theorem box21995_12_gram296_right_eq : splitChild? row21995Orientation.signs box21995_12_gram296_run0 0 0 0 5 (181738590257781) true = box21995_12_gram296_right := by decide +kernel

private def box21995_12_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram296_left.bind (run row21995Orientation.signs 32 0x71baa197a097a1649741a6b074baa097a0b1a16461b29741a6b0b690b460946074baa09760b2a0b1a164a06471329741a6b0a0647052b7327532a091a6b0b690b460946074baa197a0977385a16461b260b297819741a6b0b690b460946074baa09760b2b73275327132b690b46097b8738560b29781b69060b2b732753271327032a091732191b0b690b7207120321097b8738598b3805360b27032a0b190b1b351b251b051325021505310))).map Grid.toRows)
private def box21995_12_gram297_run0 : Option (Grid 12) := box21995_12_gram297_run0Rows.map Grid.ofRows
private theorem box21995_12_gram297_run0_eq : (box21995_12_gram296_left.bind (run row21995Orientation.signs 32 0x71baa197a097a1649741a6b074baa097a0b1a16461b29741a6b0b690b460946074baa09760b2a0b1a164a06471329741a6b0a0647052b7327532a091a6b0b690b460946074baa197a0977385a16461b260b297819741a6b0b690b460946074baa09760b2b73275327132b690b46097b8738560b29781b69060b2b732753271327032a091732191b0b690b7207120321097b8738598b3805360b27032a0b190b1b351b251b051325021505310)) = box21995_12_gram297_run0 := by decide +kernel

private def box21995_12_gram297_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram297_run0.bind (run row21995Orientation.signs 32 0x71baa197a097a1649741a6b074baa097a0b1a16461b29741a6b0b690b460946074baa09760b2a0b1a164a06471329741a6b0a0647052b7327532a091a6b0b690b460946074baa197a0977385a16461b260b297819741a6b0b690b460946074baa09760b2b73275327132b690))).map Grid.toRows)
private def box21995_12_gram297_run32 : Option (Grid 12) := box21995_12_gram297_run32Rows.map Grid.ofRows
private theorem box21995_12_gram297_run32_eq : (box21995_12_gram297_run0.bind (run row21995Orientation.signs 32 0x71baa197a097a1649741a6b074baa097a0b1a16461b29741a6b0b690b460946074baa09760b2a0b1a164a06471329741a6b0a0647052b7327532a091a6b0b690b460946074baa197a0977385a16461b260b297819741a6b0b690b460946074baa09760b2b73275327132b690)) = box21995_12_gram297_run32 := by decide +kernel

private def box21995_12_gram297_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram297_run32.bind (run row21995Orientation.signs 22 0x71baa197a097a1649741a6b074baa097a0b1a16461b29741a6b0b690b460946074baa09760b2a0b1a164a064))).map Grid.toRows)
private def box21995_12_gram297_run64 : Option (Grid 12) := box21995_12_gram297_run64Rows.map Grid.ofRows
private theorem box21995_12_gram297_run64_eq : (box21995_12_gram297_run32.bind (run row21995Orientation.signs 22 0x71baa197a097a1649741a6b074baa097a0b1a16461b29741a6b0b690b460946074baa09760b2a0b1a164a064)) = box21995_12_gram297_run64 := by decide +kernel

private theorem box21995_12_gram297_run : box21995_12_gram296_left.bind (run row21995Orientation.signs 86 0x71baa197a097a1649741a6b074baa097a0b1a16461b29741a6b0b690b460946074baa09760b2a0b1a164a06471329741a6b0a0647052b7327532a091a6b0b690b460946074baa197a0977385a16461b260b297819741a6b0b690b460946074baa09760b2b73275327132b690b46097b8738560b29781b69060b2b732753271327032a091732191b0b690b7207120321097b8738598b3805360b27032a0b190b1b351b251b051325021505310) = box21995_12_gram297_run64 :=
  run_from_eq row21995Orientation.signs 32 54 0x71baa197a097a1649741a6b074baa097a0b1a16461b29741a6b0b690b460946074baa09760b2a0b1a164a06471329741a6b0a0647052b7327532a091a6b0b690b460946074baa197a0977385a16461b260b297819741a6b0b690b460946074baa09760b2b73275327132b690b46097b8738560b29781b69060b2b732753271327032a091732191b0b690b7207120321097b8738598b3805360b27032a0b190b1b351b251b051325021505310 box21995_12_gram297_run0_eq (run_from_eq row21995Orientation.signs 32 22 0x71baa197a097a1649741a6b074baa097a0b1a16461b29741a6b0b690b460946074baa09760b2a0b1a164a06471329741a6b0a0647052b7327532a091a6b0b690b460946074baa197a0977385a16461b260b297819741a6b0b690b460946074baa09760b2b73275327132b690 box21995_12_gram297_run32_eq (box21995_12_gram297_run64_eq))

private def box21995_12_gram297_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram297_run64 0 0 1 11 (123435433934071) false).map Grid.toRows)
private def box21995_12_gram297_left : Option (Grid 12) := box21995_12_gram297_leftRows.map Grid.ofRows
private theorem box21995_12_gram297_left_eq : splitChild? row21995Orientation.signs box21995_12_gram297_run64 0 0 1 11 (123435433934071) false = box21995_12_gram297_left := by decide +kernel

private def box21995_12_gram297_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram297_run64 0 0 1 11 (123435433934071) true).map Grid.toRows)
private def box21995_12_gram297_right : Option (Grid 12) := box21995_12_gram297_rightRows.map Grid.ofRows
private theorem box21995_12_gram297_right_eq : splitChild? row21995Orientation.signs box21995_12_gram297_run64 0 0 1 11 (123435433934071) true = box21995_12_gram297_right := by decide +kernel

private def box21995_12_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram297_left.bind (run row21995Orientation.signs 32 0x976176417621712074ba71ba97b82196b7a461a4a174a164928361b27491978182719741b721a6b0b4a0b690b4609460813074ba71baa197a097a16498b380b3b25361b260b2a0b197819741a6b091b0b690b4609460b720b31074ba71baa197a097a16461b260b2b732a0b190b19781b351b251b0519741a6b0))).map Grid.toRows)
private def box21995_12_gram298_run0 : Option (Grid 12) := box21995_12_gram298_run0Rows.map Grid.ofRows
private theorem box21995_12_gram298_run0_eq : (box21995_12_gram297_left.bind (run row21995Orientation.signs 32 0x976176417621712074ba71ba97b82196b7a461a4a174a164928361b27491978182719741b721a6b0b4a0b690b4609460813074ba71baa197a097a16498b380b3b25361b260b2a0b197819741a6b091b0b690b4609460b720b31074ba71baa197a097a16461b260b2b732a0b190b19781b351b251b0519741a6b0)) = box21995_12_gram298_run0 := by decide +kernel

private def box21995_12_gram298_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram298_run0.bind (run row21995Orientation.signs 29 0x976176417621712074ba71ba97b82196b7a461a4a174a164928361b27491978182719741b721a6b0b4a0b690b4609460813074ba71baa197a097))).map Grid.toRows)
private def box21995_12_gram298_run32 : Option (Grid 12) := box21995_12_gram298_run32Rows.map Grid.ofRows
private theorem box21995_12_gram298_run32_eq : (box21995_12_gram298_run0.bind (run row21995Orientation.signs 29 0x976176417621712074ba71ba97b82196b7a461a4a174a164928361b27491978182719741b721a6b0b4a0b690b4609460813074ba71baa197a097)) = box21995_12_gram298_run32 := by decide +kernel

private theorem box21995_12_gram298_run : box21995_12_gram297_left.bind (run row21995Orientation.signs 61 0x976176417621712074ba71ba97b82196b7a461a4a174a164928361b27491978182719741b721a6b0b4a0b690b4609460813074ba71baa197a097a16498b380b3b25361b260b2a0b197819741a6b091b0b690b4609460b720b31074ba71baa197a097a16461b260b2b732a0b190b19781b351b251b0519741a6b0) = box21995_12_gram298_run32 :=
  run_from_eq row21995Orientation.signs 32 29 0x976176417621712074ba71ba97b82196b7a461a4a174a164928361b27491978182719741b721a6b0b4a0b690b4609460813074ba71baa197a097a16498b380b3b25361b260b2a0b197819741a6b091b0b690b4609460b720b31074ba71baa197a097a16461b260b2b732a0b190b19781b351b251b0519741a6b0 box21995_12_gram298_run0_eq (box21995_12_gram298_run32_eq)

def box21995_12_gram298 : Tree 12 := .close 61 0x976176417621712074ba71ba97b82196b7a461a4a174a164928361b27491978182719741b721a6b0b4a0b690b4609460813074ba71baa197a097a16498b380b3b25361b260b2a0b197819741a6b091b0b690b4609460b720b31074ba71baa197a097a16461b260b2b732a0b190b19781b351b251b0519741a6b0
private theorem box21995_12_gram298_checked : box21995_12_gram298.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram297_left = true :=
  Tree.checkToFrom_close_eq box21995_12_gram298_run (by decide +kernel)

private def box21995_12_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram297_right.bind (run row21995Orientation.signs 32 0x917676a461a4a174764242b1749197819741a6b0b4a0b690b460946074ba71baa197a097b7a4a16498b3b25361b260b2a0b1b4917491978194719741a6b091b0b690b4609460b720b31074ba71baa197a097a16461b260b2b732a0b190b19781b351b251b051974191b0))).map Grid.toRows)
private def box21995_12_gram299_run0 : Option (Grid 12) := box21995_12_gram299_run0Rows.map Grid.ofRows
private theorem box21995_12_gram299_run0_eq : (box21995_12_gram297_right.bind (run row21995Orientation.signs 32 0x917676a461a4a174764242b1749197819741a6b0b4a0b690b460946074ba71baa197a097b7a4a16498b3b25361b260b2a0b1b4917491978194719741a6b091b0b690b4609460b720b31074ba71baa197a097a16461b260b2b732a0b190b19781b351b251b051974191b0)) = box21995_12_gram299_run0 := by decide +kernel

private def box21995_12_gram299_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram299_run0.bind (run row21995Orientation.signs 21 0x917676a461a4a174764242b1749197819741a6b0b4a0b690b460946074ba71baa197a097b7a4a16498b3))).map Grid.toRows)
private def box21995_12_gram299_run32 : Option (Grid 12) := box21995_12_gram299_run32Rows.map Grid.ofRows
private theorem box21995_12_gram299_run32_eq : (box21995_12_gram299_run0.bind (run row21995Orientation.signs 21 0x917676a461a4a174764242b1749197819741a6b0b4a0b690b460946074ba71baa197a097b7a4a16498b3)) = box21995_12_gram299_run32 := by decide +kernel

private theorem box21995_12_gram299_run : box21995_12_gram297_right.bind (run row21995Orientation.signs 53 0x917676a461a4a174764242b1749197819741a6b0b4a0b690b460946074ba71baa197a097b7a4a16498b3b25361b260b2a0b1b4917491978194719741a6b091b0b690b4609460b720b31074ba71baa197a097a16461b260b2b732a0b190b19781b351b251b051974191b0) = box21995_12_gram299_run32 :=
  run_from_eq row21995Orientation.signs 32 21 0x917676a461a4a174764242b1749197819741a6b0b4a0b690b460946074ba71baa197a097b7a4a16498b3b25361b260b2a0b1b4917491978194719741a6b091b0b690b4609460b720b31074ba71baa197a097a16461b260b2b732a0b190b19781b351b251b051974191b0 box21995_12_gram299_run0_eq (box21995_12_gram299_run32_eq)

def box21995_12_gram299 : Tree 12 := .close 53 0x917676a461a4a174764242b1749197819741a6b0b4a0b690b460946074ba71baa197a097b7a4a16498b3b25361b260b2a0b1b4917491978194719741a6b091b0b690b4609460b720b31074ba71baa197a097a16461b260b2b732a0b190b19781b351b251b051974191b0
private theorem box21995_12_gram299_checked : box21995_12_gram299.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram297_right = true :=
  Tree.checkToFrom_close_eq box21995_12_gram299_run (by decide +kernel)

def box21995_12_gram297 : Tree 12 := .split 86 0x71baa197a097a1649741a6b074baa097a0b1a16461b29741a6b0b690b460946074baa09760b2a0b1a164a06471329741a6b0a0647052b7327532a091a6b0b690b460946074baa197a0977385a16461b260b297819741a6b0b690b460946074baa09760b2b73275327132b690b46097b8738560b29781b69060b2b732753271327032a091732191b0b690b7207120321097b8738598b3805360b27032a0b190b1b351b251b051325021505310 1 11 (123435433934071) box21995_12_gram298 box21995_12_gram299
private theorem box21995_12_gram297_checked : box21995_12_gram297.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram296_left = true :=
  Tree.checkToFrom_split_eq box21995_12_gram297_run box21995_12_gram297_left_eq box21995_12_gram297_right_eq box21995_12_gram298_checked box21995_12_gram299_checked

private def box21995_12_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram296_right.bind (run row21995Orientation.signs 29 0xb690b46060b2705275327132b690738560b27532b690738560b275327032b69071203210a0b973859083805360b27032b251b051325021505310))).map Grid.toRows)
private def box21995_12_gram300_run0 : Option (Grid 12) := box21995_12_gram300_run0Rows.map Grid.ofRows
private theorem box21995_12_gram300_run0_eq : (box21995_12_gram296_right.bind (run row21995Orientation.signs 29 0xb690b46060b2705275327132b690738560b27532b690738560b275327032b69071203210a0b973859083805360b27032b251b051325021505310)) = box21995_12_gram300_run0 := by decide +kernel

private theorem box21995_12_gram300_run : box21995_12_gram296_right.bind (run row21995Orientation.signs 29 0xb690b46060b2705275327132b690738560b27532b690738560b275327032b69071203210a0b973859083805360b27032b251b051325021505310) = box21995_12_gram300_run0 :=
  box21995_12_gram300_run0_eq

private def box21995_12_gram300_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram300_run0 0 0 1 11 (123435433934071) false).map Grid.toRows)
private def box21995_12_gram300_left : Option (Grid 12) := box21995_12_gram300_leftRows.map Grid.ofRows
private theorem box21995_12_gram300_left_eq : splitChild? row21995Orientation.signs box21995_12_gram300_run0 0 0 1 11 (123435433934071) false = box21995_12_gram300_left := by decide +kernel

private def box21995_12_gram300_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram300_run0 0 0 1 11 (123435433934071) true).map Grid.toRows)
private def box21995_12_gram300_right : Option (Grid 12) := box21995_12_gram300_rightRows.map Grid.ofRows
private theorem box21995_12_gram300_right_eq : splitChild? row21995Orientation.signs box21995_12_gram300_run0 0 0 1 11 (123435433934071) true = box21995_12_gram300_right := by decide +kernel

private def box21995_12_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram300_left.bind (run row21995Orientation.signs 32 0x917676a461a4a174764242b1749197819741a6b0b4a0b460946074ba71baa197a097b7a4a164a06461b2b73240b174919781b4719741a6b0b4a0b690b460946074baa0977385719460b2b732753240b17491a091974191b0b690b460946074ba97b8738598b385b3b25360b2b690b460b720b31060b2b251b051))).map Grid.toRows)
private def box21995_12_gram301_run0 : Option (Grid 12) := box21995_12_gram301_run0Rows.map Grid.ofRows
private theorem box21995_12_gram301_run0_eq : (box21995_12_gram300_left.bind (run row21995Orientation.signs 32 0x917676a461a4a174764242b1749197819741a6b0b4a0b460946074ba71baa197a097b7a4a164a06461b2b73240b174919781b4719741a6b0b4a0b690b460946074baa0977385719460b2b732753240b17491a091974191b0b690b460946074ba97b8738598b385b3b25360b2b690b460b720b31060b2b251b051)) = box21995_12_gram301_run0 := by decide +kernel

private def box21995_12_gram301_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram301_run0.bind (run row21995Orientation.signs 29 0x917676a461a4a174764242b1749197819741a6b0b4a0b460946074ba71baa197a097b7a4a164a06461b2b73240b174919781b4719741a6b0b4a0))).map Grid.toRows)
private def box21995_12_gram301_run32 : Option (Grid 12) := box21995_12_gram301_run32Rows.map Grid.ofRows
private theorem box21995_12_gram301_run32_eq : (box21995_12_gram301_run0.bind (run row21995Orientation.signs 29 0x917676a461a4a174764242b1749197819741a6b0b4a0b460946074ba71baa197a097b7a4a164a06461b2b73240b174919781b4719741a6b0b4a0)) = box21995_12_gram301_run32 := by decide +kernel

private theorem box21995_12_gram301_run : box21995_12_gram300_left.bind (run row21995Orientation.signs 61 0x917676a461a4a174764242b1749197819741a6b0b4a0b460946074ba71baa197a097b7a4a164a06461b2b73240b174919781b4719741a6b0b4a0b690b460946074baa0977385719460b2b732753240b17491a091974191b0b690b460946074ba97b8738598b385b3b25360b2b690b460b720b31060b2b251b051) = box21995_12_gram301_run32 :=
  run_from_eq row21995Orientation.signs 32 29 0x917676a461a4a174764242b1749197819741a6b0b4a0b460946074ba71baa197a097b7a4a164a06461b2b73240b174919781b4719741a6b0b4a0b690b460946074baa0977385719460b2b732753240b17491a091974191b0b690b460946074ba97b8738598b385b3b25360b2b690b460b720b31060b2b251b051 box21995_12_gram301_run0_eq (box21995_12_gram301_run32_eq)

def box21995_12_gram301 : Tree 12 := .close 61 0x917676a461a4a174764242b1749197819741a6b0b4a0b460946074ba71baa197a097b7a4a164a06461b2b73240b174919781b4719741a6b0b4a0b690b460946074baa0977385719460b2b732753240b17491a091974191b0b690b460946074ba97b8738598b385b3b25360b2b690b460b720b31060b2b251b051
private theorem box21995_12_gram301_checked : box21995_12_gram301.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram300_left = true :=
  Tree.checkToFrom_close_eq box21995_12_gram301_run (by decide +kernel)

private def box21995_12_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram300_right.bind (run row21995Orientation.signs 32 0x917676a461a4a174764242b1749197819741a6b0a1b0b4a0b690b460946074baa0977194a164a06461b260b2409194719741a6b0b690b4609460b72074ba97b8a097719498b3b25360b2a0914091978191b0b690b4609460b720b31074ba97b898b360b2b73290b1b351b251b051))).map Grid.toRows)
private def box21995_12_gram302_run0 : Option (Grid 12) := box21995_12_gram302_run0Rows.map Grid.ofRows
private theorem box21995_12_gram302_run0_eq : (box21995_12_gram300_right.bind (run row21995Orientation.signs 32 0x917676a461a4a174764242b1749197819741a6b0a1b0b4a0b690b460946074baa0977194a164a06461b260b2409194719741a6b0b690b4609460b72074ba97b8a097719498b3b25360b2a0914091978191b0b690b4609460b720b31074ba97b898b360b2b73290b1b351b251b051)) = box21995_12_gram302_run0 := by decide +kernel

private def box21995_12_gram302_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram302_run0.bind (run row21995Orientation.signs 23 0x917676a461a4a174764242b1749197819741a6b0a1b0b4a0b690b460946074baa0977194a164a06461b260b24091))).map Grid.toRows)
private def box21995_12_gram302_run32 : Option (Grid 12) := box21995_12_gram302_run32Rows.map Grid.ofRows
private theorem box21995_12_gram302_run32_eq : (box21995_12_gram302_run0.bind (run row21995Orientation.signs 23 0x917676a461a4a174764242b1749197819741a6b0a1b0b4a0b690b460946074baa0977194a164a06461b260b24091)) = box21995_12_gram302_run32 := by decide +kernel

private theorem box21995_12_gram302_run : box21995_12_gram300_right.bind (run row21995Orientation.signs 55 0x917676a461a4a174764242b1749197819741a6b0a1b0b4a0b690b460946074baa0977194a164a06461b260b2409194719741a6b0b690b4609460b72074ba97b8a097719498b3b25360b2a0914091978191b0b690b4609460b720b31074ba97b898b360b2b73290b1b351b251b051) = box21995_12_gram302_run32 :=
  run_from_eq row21995Orientation.signs 32 23 0x917676a461a4a174764242b1749197819741a6b0a1b0b4a0b690b460946074baa0977194a164a06461b260b2409194719741a6b0b690b4609460b72074ba97b8a097719498b3b25360b2a0914091978191b0b690b4609460b720b31074ba97b898b360b2b73290b1b351b251b051 box21995_12_gram302_run0_eq (box21995_12_gram302_run32_eq)

def box21995_12_gram302 : Tree 12 := .close 55 0x917676a461a4a174764242b1749197819741a6b0a1b0b4a0b690b460946074baa0977194a164a06461b260b2409194719741a6b0b690b4609460b72074ba97b8a097719498b3b25360b2a0914091978191b0b690b4609460b720b31074ba97b898b360b2b73290b1b351b251b051
private theorem box21995_12_gram302_checked : box21995_12_gram302.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram300_right = true :=
  Tree.checkToFrom_close_eq box21995_12_gram302_run (by decide +kernel)

def box21995_12_gram300 : Tree 12 := .split 29 0xb690b46060b2705275327132b690738560b27532b690738560b275327032b69071203210a0b973859083805360b27032b251b051325021505310 1 11 (123435433934071) box21995_12_gram301 box21995_12_gram302
private theorem box21995_12_gram300_checked : box21995_12_gram300.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram296_right = true :=
  Tree.checkToFrom_split_eq box21995_12_gram300_run box21995_12_gram300_left_eq box21995_12_gram300_right_eq box21995_12_gram301_checked box21995_12_gram302_checked

def box21995_12_gram296 : Tree 12 := .split 8 0xa1b998b391b0b690a0b2b351b251b051 0 5 (181738590257781) box21995_12_gram297 box21995_12_gram300
theorem box21995_12_gram296_checked : box21995_12_gram296.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram288_right = true :=
  Tree.checkToFrom_split_eq box21995_12_gram296_run box21995_12_gram296_left_eq box21995_12_gram296_right_eq box21995_12_gram297_checked box21995_12_gram300_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
