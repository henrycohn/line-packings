module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box10.Bounds

/-! # Gram checks for row 19941 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_10_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram94_right.bind (run row19941Orientation.signs 10 0x65326320605250b1b073708187b381b3b051b731))).map Grid.toRows)
private def box19941_10_gram114_run0 : Option (Grid 12) := box19941_10_gram114_run0Rows.map Grid.ofRows
private theorem box19941_10_gram114_run0_eq : (box19941_10_gram94_right.bind (run row19941Orientation.signs 10 0x65326320605250b1b073708187b381b3b051b731)) = box19941_10_gram114_run0 := by decide +kernel

private theorem box19941_10_gram114_run : box19941_10_gram94_right.bind (run row19941Orientation.signs 10 0x65326320605250b1b073708187b381b3b051b731) = box19941_10_gram114_run0 :=
  box19941_10_gram114_run0_eq

private def box19941_10_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram114_run0 0 0 4 11 (42338082536305) false).map Grid.toRows)
private def box19941_10_gram114_left : Option (Grid 12) := box19941_10_gram114_leftRows.map Grid.ofRows
private theorem box19941_10_gram114_left_eq : splitChild? row19941Orientation.signs box19941_10_gram114_run0 0 0 4 11 (42338082536305) false = box19941_10_gram114_left := by decide +kernel

private def box19941_10_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram114_run0 0 0 4 11 (42338082536305) true).map Grid.toRows)
private def box19941_10_gram114_right : Option (Grid 12) := box19941_10_gram114_rightRows.map Grid.ofRows
private theorem box19941_10_gram114_right_eq : splitChild? row19941Orientation.signs box19941_10_gram114_run0 0 0 4 11 (42338082536305) true = box19941_10_gram114_right := by decide +kernel

private def box19941_10_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram114_left.bind (run row19941Orientation.signs 6 0x6153a341a5b4a1b454b143b1))).map Grid.toRows)
private def box19941_10_gram115_run0 : Option (Grid 12) := box19941_10_gram115_run0Rows.map Grid.ofRows
private theorem box19941_10_gram115_run0_eq : (box19941_10_gram114_left.bind (run row19941Orientation.signs 6 0x6153a341a5b4a1b454b143b1)) = box19941_10_gram115_run0 := by decide +kernel

private theorem box19941_10_gram115_run : box19941_10_gram114_left.bind (run row19941Orientation.signs 6 0x6153a341a5b4a1b454b143b1) = box19941_10_gram115_run0 :=
  box19941_10_gram115_run0_eq

private def box19941_10_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram115_run0 0 0 3 11 (-125830220430233) false).map Grid.toRows)
private def box19941_10_gram115_left : Option (Grid 12) := box19941_10_gram115_leftRows.map Grid.ofRows
private theorem box19941_10_gram115_left_eq : splitChild? row19941Orientation.signs box19941_10_gram115_run0 0 0 3 11 (-125830220430233) false = box19941_10_gram115_left := by decide +kernel

private def box19941_10_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram115_run0 0 0 3 11 (-125830220430233) true).map Grid.toRows)
private def box19941_10_gram115_right : Option (Grid 12) := box19941_10_gram115_rightRows.map Grid.ofRows
private theorem box19941_10_gram115_right_eq : splitChild? row19941Orientation.signs box19941_10_gram115_run0 0 0 3 11 (-125830220430233) true = box19941_10_gram115_right := by decide +kernel

private def box19941_10_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram115_left.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_10_gram116_run0 : Option (Grid 12) := box19941_10_gram116_run0Rows.map Grid.ofRows
private theorem box19941_10_gram116_run0_eq : (box19941_10_gram115_left.bind (run row19941Orientation.signs 1 0xb031)) = box19941_10_gram116_run0 := by decide +kernel

private theorem box19941_10_gram116_run : box19941_10_gram115_left.bind (run row19941Orientation.signs 1 0xb031) = box19941_10_gram116_run0 :=
  box19941_10_gram116_run0_eq

def box19941_10_gram116 : Tree 12 := .close 1 0xb031
private theorem box19941_10_gram116_checked : box19941_10_gram116.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram115_left = true :=
  Tree.checkToFrom_close_eq box19941_10_gram116_run (by decide +kernel)

private def box19941_10_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram115_right.bind (run row19941Orientation.signs 31 0x8094906292719761618061b460b4869491849781b67184b064b0b6a79184718381738073a6536052b671403184b0612043ba50b487b3a5b381b370b3b073))).map Grid.toRows)
private def box19941_10_gram117_run0 : Option (Grid 12) := box19941_10_gram117_run0Rows.map Grid.ofRows
private theorem box19941_10_gram117_run0_eq : (box19941_10_gram115_right.bind (run row19941Orientation.signs 31 0x8094906292719761618061b460b4869491849781b67184b064b0b6a79184718381738073a6536052b671403184b0612043ba50b487b3a5b381b370b3b073)) = box19941_10_gram117_run0 := by decide +kernel

private theorem box19941_10_gram117_run : box19941_10_gram115_right.bind (run row19941Orientation.signs 31 0x8094906292719761618061b460b4869491849781b67184b064b0b6a79184718381738073a6536052b671403184b0612043ba50b487b3a5b381b370b3b073) = box19941_10_gram117_run0 :=
  box19941_10_gram117_run0_eq

def box19941_10_gram117 : Tree 12 := .close 31 0x8094906292719761618061b460b4869491849781b67184b064b0b6a79184718381738073a6536052b671403184b0612043ba50b487b3a5b381b370b3b073
private theorem box19941_10_gram117_checked : box19941_10_gram117.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram115_right = true :=
  Tree.checkToFrom_close_eq box19941_10_gram117_run (by decide +kernel)

def box19941_10_gram115 : Tree 12 := .split 6 0x6153a341a5b4a1b454b143b1 3 11 (-125830220430233) box19941_10_gram116 box19941_10_gram117
private theorem box19941_10_gram115_checked : box19941_10_gram115.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram114_left = true :=
  Tree.checkToFrom_split_eq box19941_10_gram115_run box19941_10_gram115_left_eq box19941_10_gram115_right_eq box19941_10_gram116_checked box19941_10_gram117_checked

private def box19941_10_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram114_right.bind (run row19941Orientation.signs 32 0x421040984296219664b561b580949274917480739062653292719761726184b063b097a6429661b5926561b460b49184a9649564b65470b3653264b142b1b05184b061b5a6756375b26561b49574a6535062653263b0b6a760b4b65471838173a65365329781b67164b0b6a76375a653615361526532637575b4a974605250b19541a34174baa5b4a1b4918487b381b3b07354b143b1b34184b0))).map Grid.toRows)
private def box19941_10_gram118_run0 : Option (Grid 12) := box19941_10_gram118_run0Rows.map Grid.ofRows
private theorem box19941_10_gram118_run0_eq : (box19941_10_gram114_right.bind (run row19941Orientation.signs 32 0x421040984296219664b561b580949274917480739062653292719761726184b063b097a6429661b5926561b460b49184a9649564b65470b3653264b142b1b05184b061b5a6756375b26561b49574a6535062653263b0b6a760b4b65471838173a65365329781b67164b0b6a76375a653615361526532637575b4a974605250b19541a34174baa5b4a1b4918487b381b3b07354b143b1b34184b0)) = box19941_10_gram118_run0 := by decide +kernel

private def box19941_10_gram118_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram118_run0.bind (run row19941Orientation.signs 32 0x421040984296219664b561b580949274917480739062653292719761726184b063b097a6429661b5926561b460b49184a9649564b65470b3653264b142b1b05184b061b5a6756375b26561b49574a6535062653263b0b6a760b4))).map Grid.toRows)
private def box19941_10_gram118_run32 : Option (Grid 12) := box19941_10_gram118_run32Rows.map Grid.ofRows
private theorem box19941_10_gram118_run32_eq : (box19941_10_gram118_run0.bind (run row19941Orientation.signs 32 0x421040984296219664b561b580949274917480739062653292719761726184b063b097a6429661b5926561b460b49184a9649564b65470b3653264b142b1b05184b061b5a6756375b26561b49574a6535062653263b0b6a760b4)) = box19941_10_gram118_run32 := by decide +kernel

private def box19941_10_gram118_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram118_run32.bind (run row19941Orientation.signs 13 0x421040984296219664b561b58094927491748073906265329271))).map Grid.toRows)
private def box19941_10_gram118_run64 : Option (Grid 12) := box19941_10_gram118_run64Rows.map Grid.ofRows
private theorem box19941_10_gram118_run64_eq : (box19941_10_gram118_run32.bind (run row19941Orientation.signs 13 0x421040984296219664b561b58094927491748073906265329271)) = box19941_10_gram118_run64 := by decide +kernel

private theorem box19941_10_gram118_run : box19941_10_gram114_right.bind (run row19941Orientation.signs 77 0x421040984296219664b561b580949274917480739062653292719761726184b063b097a6429661b5926561b460b49184a9649564b65470b3653264b142b1b05184b061b5a6756375b26561b49574a6535062653263b0b6a760b4b65471838173a65365329781b67164b0b6a76375a653615361526532637575b4a974605250b19541a34174baa5b4a1b4918487b381b3b07354b143b1b34184b0) = box19941_10_gram118_run64 :=
  run_from_eq row19941Orientation.signs 32 45 0x421040984296219664b561b580949274917480739062653292719761726184b063b097a6429661b5926561b460b49184a9649564b65470b3653264b142b1b05184b061b5a6756375b26561b49574a6535062653263b0b6a760b4b65471838173a65365329781b67164b0b6a76375a653615361526532637575b4a974605250b19541a34174baa5b4a1b4918487b381b3b07354b143b1b34184b0 box19941_10_gram118_run0_eq (run_from_eq row19941Orientation.signs 32 13 0x421040984296219664b561b580949274917480739062653292719761726184b063b097a6429661b5926561b460b49184a9649564b65470b3653264b142b1b05184b061b5a6756375b26561b49574a6535062653263b0b6a760b4 box19941_10_gram118_run32_eq (box19941_10_gram118_run64_eq))

def box19941_10_gram118 : Tree 12 := .close 77 0x421040984296219664b561b580949274917480739062653292719761726184b063b097a6429661b5926561b460b49184a9649564b65470b3653264b142b1b05184b061b5a6756375b26561b49574a6535062653263b0b6a760b4b65471838173a65365329781b67164b0b6a76375a653615361526532637575b4a974605250b19541a34174baa5b4a1b4918487b381b3b07354b143b1b34184b0
private theorem box19941_10_gram118_checked : box19941_10_gram118.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram114_right = true :=
  Tree.checkToFrom_close_eq box19941_10_gram118_run (by decide +kernel)

def box19941_10_gram114 : Tree 12 := .split 10 0x65326320605250b1b073708187b381b3b051b731 4 11 (42338082536305) box19941_10_gram115 box19941_10_gram118
theorem box19941_10_gram114_checked : box19941_10_gram114.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram94_right = true :=
  Tree.checkToFrom_split_eq box19941_10_gram114_run box19941_10_gram114_left_eq box19941_10_gram114_right_eq box19941_10_gram115_checked box19941_10_gram118_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
