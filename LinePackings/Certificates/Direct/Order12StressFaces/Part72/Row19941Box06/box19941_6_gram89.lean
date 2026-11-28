module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box06.Bounds

/-! # Gram checks for row 19941 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_6_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram65_right.bind (run row19941Orientation.signs 8 0x74ba70b4b74174bab74174bab74174ba))).map Grid.toRows)
private def box19941_6_gram89_run0 : Option (Grid 12) := box19941_6_gram89_run0Rows.map Grid.ofRows
private theorem box19941_6_gram89_run0_eq : (box19941_6_gram65_right.bind (run row19941Orientation.signs 8 0x74ba70b4b74174bab74174bab74174ba)) = box19941_6_gram89_run0 := by decide +kernel

private theorem box19941_6_gram89_run : box19941_6_gram65_right.bind (run row19941Orientation.signs 8 0x74ba70b4b74174bab74174bab74174ba) = box19941_6_gram89_run0 :=
  box19941_6_gram89_run0_eq

private def box19941_6_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram89_run0 0 0 3 11 (-145946422571161) false).map Grid.toRows)
private def box19941_6_gram89_left : Option (Grid 12) := box19941_6_gram89_leftRows.map Grid.ofRows
private theorem box19941_6_gram89_left_eq : splitChild? row19941Orientation.signs box19941_6_gram89_run0 0 0 3 11 (-145946422571161) false = box19941_6_gram89_left := by decide +kernel

private def box19941_6_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram89_run0 0 0 3 11 (-145946422571161) true).map Grid.toRows)
private def box19941_6_gram89_right : Option (Grid 12) := box19941_6_gram89_rightRows.map Grid.ofRows
private theorem box19941_6_gram89_right_eq : splitChild? row19941Orientation.signs box19941_6_gram89_run0 0 0 3 11 (-145946422571161) true = box19941_6_gram89_right := by decide +kernel

private def box19941_6_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram89_left.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_6_gram90_run0 : Option (Grid 12) := box19941_6_gram90_run0Rows.map Grid.ofRows
private theorem box19941_6_gram90_run0_eq : (box19941_6_gram89_left.bind (run row19941Orientation.signs 1 0xb031)) = box19941_6_gram90_run0 := by decide +kernel

private theorem box19941_6_gram90_run : box19941_6_gram89_left.bind (run row19941Orientation.signs 1 0xb031) = box19941_6_gram90_run0 :=
  box19941_6_gram90_run0_eq

def box19941_6_gram90 : Tree 12 := .close 1 0xb031
private theorem box19941_6_gram90_checked : box19941_6_gram90.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram89_left = true :=
  Tree.checkToFrom_close_eq box19941_6_gram90_run (by decide +kernel)

private def box19941_6_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram89_right.bind (run row19941Orientation.signs 9 0x74bab74174bab073b74174ba70b4b073b741))).map Grid.toRows)
private def box19941_6_gram91_run0 : Option (Grid 12) := box19941_6_gram91_run0Rows.map Grid.ofRows
private theorem box19941_6_gram91_run0_eq : (box19941_6_gram89_right.bind (run row19941Orientation.signs 9 0x74bab74174bab073b74174ba70b4b073b741)) = box19941_6_gram91_run0 := by decide +kernel

private theorem box19941_6_gram91_run : box19941_6_gram89_right.bind (run row19941Orientation.signs 9 0x74bab74174bab073b74174ba70b4b073b741) = box19941_6_gram91_run0 :=
  box19941_6_gram91_run0_eq

private def box19941_6_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram91_run0 0 0 1 11 (87423006527693) false).map Grid.toRows)
private def box19941_6_gram91_left : Option (Grid 12) := box19941_6_gram91_leftRows.map Grid.ofRows
private theorem box19941_6_gram91_left_eq : splitChild? row19941Orientation.signs box19941_6_gram91_run0 0 0 1 11 (87423006527693) false = box19941_6_gram91_left := by decide +kernel

private def box19941_6_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram91_run0 0 0 1 11 (87423006527693) true).map Grid.toRows)
private def box19941_6_gram91_right : Option (Grid 12) := box19941_6_gram91_rightRows.map Grid.ofRows
private theorem box19941_6_gram91_right_eq : splitChild? row19941Orientation.signs box19941_6_gram91_run0 0 0 1 11 (87423006527693) true = box19941_6_gram91_right := by decide +kernel

private def box19941_6_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram91_left.bind (run row19941Orientation.signs 3 0xb7a474b1b741))).map Grid.toRows)
private def box19941_6_gram92_run0 : Option (Grid 12) := box19941_6_gram92_run0Rows.map Grid.ofRows
private theorem box19941_6_gram92_run0_eq : (box19941_6_gram91_left.bind (run row19941Orientation.signs 3 0xb7a474b1b741)) = box19941_6_gram92_run0 := by decide +kernel

private theorem box19941_6_gram92_run : box19941_6_gram91_left.bind (run row19941Orientation.signs 3 0xb7a474b1b741) = box19941_6_gram92_run0 :=
  box19941_6_gram92_run0_eq

def box19941_6_gram92 : Tree 12 := .close 3 0xb7a474b1b741
private theorem box19941_6_gram92_checked : box19941_6_gram92.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram91_left = true :=
  Tree.checkToFrom_close_eq box19941_6_gram92_run (by decide +kernel)

private def box19941_6_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram91_right.bind (run row19941Orientation.signs 32 0x973197219321724072302130931032104296219661b47094b6749174906261526052653264b190b150b1b47192719761b7414231903174bab6a76375437575b461b460b4b974b674a6749174b07372536152653264b1b471b741b34174bab6a76375437597b475b461b470b491a4a974b674a6746152653254b1b471b74164b074bab6a7637575b4a1b4a674653254b1b671b471b74164b06320612074bab6a7a674605250b1b671b051b741))).map Grid.toRows)
private def box19941_6_gram93_run0 : Option (Grid 12) := box19941_6_gram93_run0Rows.map Grid.ofRows
private theorem box19941_6_gram93_run0_eq : (box19941_6_gram91_right.bind (run row19941Orientation.signs 32 0x973197219321724072302130931032104296219661b47094b6749174906261526052653264b190b150b1b47192719761b7414231903174bab6a76375437575b461b460b4b974b674a6749174b07372536152653264b1b471b741b34174bab6a76375437597b475b461b470b491a4a974b674a6746152653254b1b471b74164b074bab6a7637575b4a1b4a674653254b1b671b471b74164b06320612074bab6a7a674605250b1b671b051b741)) = box19941_6_gram93_run0 := by decide +kernel

private def box19941_6_gram93_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram93_run0.bind (run row19941Orientation.signs 32 0x973197219321724072302130931032104296219661b47094b6749174906261526052653264b190b150b1b47192719761b7414231903174bab6a76375437575b461b460b4b974b674a6749174b07372536152653264b1b471b741b34174bab6a76375437597b475b461b470b4))).map Grid.toRows)
private def box19941_6_gram93_run32 : Option (Grid 12) := box19941_6_gram93_run32Rows.map Grid.ofRows
private theorem box19941_6_gram93_run32_eq : (box19941_6_gram93_run0.bind (run row19941Orientation.signs 32 0x973197219321724072302130931032104296219661b47094b6749174906261526052653264b190b150b1b47192719761b7414231903174bab6a76375437575b461b460b4b974b674a6749174b07372536152653264b1b471b741b34174bab6a76375437597b475b461b470b4)) = box19941_6_gram93_run32 := by decide +kernel

private def box19941_6_gram93_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram93_run32.bind (run row19941Orientation.signs 22 0x973197219321724072302130931032104296219661b47094b6749174906261526052653264b190b150b1b471))).map Grid.toRows)
private def box19941_6_gram93_run64 : Option (Grid 12) := box19941_6_gram93_run64Rows.map Grid.ofRows
private theorem box19941_6_gram93_run64_eq : (box19941_6_gram93_run32.bind (run row19941Orientation.signs 22 0x973197219321724072302130931032104296219661b47094b6749174906261526052653264b190b150b1b471)) = box19941_6_gram93_run64 := by decide +kernel

private theorem box19941_6_gram93_run : box19941_6_gram91_right.bind (run row19941Orientation.signs 86 0x973197219321724072302130931032104296219661b47094b6749174906261526052653264b190b150b1b47192719761b7414231903174bab6a76375437575b461b460b4b974b674a6749174b07372536152653264b1b471b741b34174bab6a76375437597b475b461b470b491a4a974b674a6746152653254b1b471b74164b074bab6a7637575b4a1b4a674653254b1b671b471b74164b06320612074bab6a7a674605250b1b671b051b741) = box19941_6_gram93_run64 :=
  run_from_eq row19941Orientation.signs 32 54 0x973197219321724072302130931032104296219661b47094b6749174906261526052653264b190b150b1b47192719761b7414231903174bab6a76375437575b461b460b4b974b674a6749174b07372536152653264b1b471b741b34174bab6a76375437597b475b461b470b491a4a974b674a6746152653254b1b471b74164b074bab6a7637575b4a1b4a674653254b1b671b471b74164b06320612074bab6a7a674605250b1b671b051b741 box19941_6_gram93_run0_eq (run_from_eq row19941Orientation.signs 32 22 0x973197219321724072302130931032104296219661b47094b6749174906261526052653264b190b150b1b47192719761b7414231903174bab6a76375437575b461b460b4b974b674a6749174b07372536152653264b1b471b741b34174bab6a76375437597b475b461b470b4 box19941_6_gram93_run32_eq (box19941_6_gram93_run64_eq))

def box19941_6_gram93 : Tree 12 := .close 86 0x973197219321724072302130931032104296219661b47094b6749174906261526052653264b190b150b1b47192719761b7414231903174bab6a76375437575b461b460b4b974b674a6749174b07372536152653264b1b471b741b34174bab6a76375437597b475b461b470b491a4a974b674a6746152653254b1b471b74164b074bab6a7637575b4a1b4a674653254b1b671b471b74164b06320612074bab6a7a674605250b1b671b051b741
private theorem box19941_6_gram93_checked : box19941_6_gram93.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram91_right = true :=
  Tree.checkToFrom_close_eq box19941_6_gram93_run (by decide +kernel)

def box19941_6_gram91 : Tree 12 := .split 9 0x74bab74174bab073b74174ba70b4b073b741 1 11 (87423006527693) box19941_6_gram92 box19941_6_gram93
private theorem box19941_6_gram91_checked : box19941_6_gram91.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram89_right = true :=
  Tree.checkToFrom_split_eq box19941_6_gram91_run box19941_6_gram91_left_eq box19941_6_gram91_right_eq box19941_6_gram92_checked box19941_6_gram93_checked

def box19941_6_gram89 : Tree 12 := .split 8 0x74ba70b4b74174bab74174bab74174ba 3 11 (-145946422571161) box19941_6_gram90 box19941_6_gram91
theorem box19941_6_gram89_checked : box19941_6_gram89.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram65_right = true :=
  Tree.checkToFrom_split_eq box19941_6_gram89_run box19941_6_gram89_left_eq box19941_6_gram89_right_eq box19941_6_gram90_checked box19941_6_gram91_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
