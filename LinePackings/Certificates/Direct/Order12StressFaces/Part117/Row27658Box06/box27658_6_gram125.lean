module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box06.Bounds

/-! # Gram checks for row 27658 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27658_6_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram124_left.bind (run row27658Orientation.signs 15 0x547143717130731070317130731070314031435073104371507170317310))).map Grid.toRows)
private def box27658_6_gram125_run0 : Option (Grid 12) := box27658_6_gram125_run0Rows.map Grid.ofRows
private theorem box27658_6_gram125_run0_eq : (box27658_6_gram124_left.bind (run row27658Orientation.signs 15 0x547143717130731070317130731070314031435073104371507170317310)) = box27658_6_gram125_run0 := by decide +kernel

private theorem box27658_6_gram125_run : box27658_6_gram124_left.bind (run row27658Orientation.signs 15 0x547143717130731070317130731070314031435073104371507170317310) = box27658_6_gram125_run0 :=
  box27658_6_gram125_run0_eq

private def box27658_6_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram125_run0 0 0 0 7 (127075922843140) false).map Grid.toRows)
private def box27658_6_gram125_left : Option (Grid 12) := box27658_6_gram125_leftRows.map Grid.ofRows
private theorem box27658_6_gram125_left_eq : splitChild? row27658Orientation.signs box27658_6_gram125_run0 0 0 0 7 (127075922843140) false = box27658_6_gram125_left := by decide +kernel

private def box27658_6_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram125_run0 0 0 0 7 (127075922843140) true).map Grid.toRows)
private def box27658_6_gram125_right : Option (Grid 12) := box27658_6_gram125_rightRows.map Grid.ofRows
private theorem box27658_6_gram125_right_eq : splitChild? row27658Orientation.signs box27658_6_gram125_run0 0 0 0 7 (127075922843140) true = box27658_6_gram125_right := by decide +kernel

private def box27658_6_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram125_left.bind (run row27658Orientation.signs 32 0x327676a573a563a56375a76565a3a763a753a352a3b9a296a9509540a052a29692539053a9b6b6a5b593954065bab593905350319540657352739053a0625341504140319540b384607390537632547143715071534140313270954071307310))).map Grid.toRows)
private def box27658_6_gram126_run0 : Option (Grid 12) := box27658_6_gram126_run0Rows.map Grid.ofRows
private theorem box27658_6_gram126_run0_eq : (box27658_6_gram125_left.bind (run row27658Orientation.signs 32 0x327676a573a563a56375a76565a3a763a753a352a3b9a296a9509540a052a29692539053a9b6b6a5b593954065bab593905350319540657352739053a0625341504140319540b384607390537632547143715071534140313270954071307310)) = box27658_6_gram126_run0 := by decide +kernel

private def box27658_6_gram126_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram126_run0.bind (run row27658Orientation.signs 16 0x327676a573a563a56375a76565a3a763a753a352a3b9a296a9509540a052a296))).map Grid.toRows)
private def box27658_6_gram126_run32 : Option (Grid 12) := box27658_6_gram126_run32Rows.map Grid.ofRows
private theorem box27658_6_gram126_run32_eq : (box27658_6_gram126_run0.bind (run row27658Orientation.signs 16 0x327676a573a563a56375a76565a3a763a753a352a3b9a296a9509540a052a296)) = box27658_6_gram126_run32 := by decide +kernel

private theorem box27658_6_gram126_run : box27658_6_gram125_left.bind (run row27658Orientation.signs 48 0x327676a573a563a56375a76565a3a763a753a352a3b9a296a9509540a052a29692539053a9b6b6a5b593954065bab593905350319540657352739053a0625341504140319540b384607390537632547143715071534140313270954071307310) = box27658_6_gram126_run32 :=
  run_from_eq row27658Orientation.signs 32 16 0x327676a573a563a56375a76565a3a763a753a352a3b9a296a9509540a052a29692539053a9b6b6a5b593954065bab593905350319540657352739053a0625341504140319540b384607390537632547143715071534140313270954071307310 box27658_6_gram126_run0_eq (box27658_6_gram126_run32_eq)

def box27658_6_gram126 : Tree 12 := .close 48 0x327676a573a563a56375a76565a3a763a753a352a3b9a296a9509540a052a29692539053a9b6b6a5b593954065bab593905350319540657352739053a0625341504140319540b384607390537632547143715071534140313270954071307310
private theorem box27658_6_gram126_checked : box27658_6_gram126.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram125_left = true :=
  Tree.checkToFrom_close_eq box27658_6_gram126_run (by decide +kernel)

private def box27658_6_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram125_right.bind (run row27658Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27658_6_gram127_run0 : Option (Grid 12) := box27658_6_gram127_run0Rows.map Grid.ofRows
private theorem box27658_6_gram127_run0_eq : (box27658_6_gram125_right.bind (run row27658Orientation.signs 1 0x7210)) = box27658_6_gram127_run0 := by decide +kernel

private theorem box27658_6_gram127_run : box27658_6_gram125_right.bind (run row27658Orientation.signs 1 0x7210) = box27658_6_gram127_run0 :=
  box27658_6_gram127_run0_eq

def box27658_6_gram127 : Tree 12 := .close 1 0x7210
private theorem box27658_6_gram127_checked : box27658_6_gram127.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram125_right = true :=
  Tree.checkToFrom_close_eq box27658_6_gram127_run (by decide +kernel)

def box27658_6_gram125 : Tree 12 := .split 15 0x547143717130731070317130731070314031435073104371507170317310 0 7 (127075922843140) box27658_6_gram126 box27658_6_gram127
theorem box27658_6_gram125_checked : box27658_6_gram125.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram124_left = true :=
  Tree.checkToFrom_split_eq box27658_6_gram125_run box27658_6_gram125_left_eq box27658_6_gram125_right_eq box27658_6_gram126_checked box27658_6_gram127_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
