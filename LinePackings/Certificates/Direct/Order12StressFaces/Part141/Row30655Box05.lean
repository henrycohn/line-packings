module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30655Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30655Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30655 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30655_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30655Pattern row30655Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box30655_5_start : Option (Grid 12) := box30655_5_startRows.map Grid.ofRows
private theorem box30655_5_start_eq : (some (angleStart row30655Pattern row30655Cuts (208590549928640, 208959985835573))) = box30655_5_start := by decide +kernel

private def box30655_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30655_5_start.bind (run row30655Orientation.signs 28 0xb3a9b452549292b653964396b296a3956395b29563a953b8529698b5b895a3959264649295ba63b964a942a795b692a6b1a592a471a471a2))).map Grid.toRows)
private def box30655_5_gram0_run0 : Option (Grid 12) := box30655_5_gram0_run0Rows.map Grid.ofRows
private theorem box30655_5_gram0_run0_eq : (box30655_5_start.bind (run row30655Orientation.signs 28 0xb3a9b452549292b653964396b296a3956395b29563a953b8529698b5b895a3959264649295ba63b964a942a795b692a6b1a592a471a471a2)) = box30655_5_gram0_run0 := by decide +kernel

private theorem box30655_5_gram0_run : box30655_5_start.bind (run row30655Orientation.signs 28 0xb3a9b452549292b653964396b296a3956395b29563a953b8529698b5b895a3959264649295ba63b964a942a795b692a6b1a592a471a471a2) = box30655_5_gram0_run0 :=
  box30655_5_gram0_run0_eq

private def box30655_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30655Orientation.signs box30655_5_gram0_run0 0 0 4 11 (-142654561083721) false).map Grid.toRows)
private def box30655_5_gram0_left : Option (Grid 12) := box30655_5_gram0_leftRows.map Grid.ofRows
private theorem box30655_5_gram0_left_eq : splitChild? row30655Orientation.signs box30655_5_gram0_run0 0 0 4 11 (-142654561083721) false = box30655_5_gram0_left := by decide +kernel

private def box30655_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30655Orientation.signs box30655_5_gram0_run0 0 0 4 11 (-142654561083721) true).map Grid.toRows)
private def box30655_5_gram0_right : Option (Grid 12) := box30655_5_gram0_rightRows.map Grid.ofRows
private theorem box30655_5_gram0_right_eq : splitChild? row30655Orientation.signs box30655_5_gram0_run0 0 0 4 11 (-142654561083721) true = box30655_5_gram0_right := by decide +kernel

private def box30655_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30655_5_gram0_left.bind (run row30655Orientation.signs 11 0x61433120b3a94396a3956395329521a4926464b953b8))).map Grid.toRows)
private def box30655_5_gram1_run0 : Option (Grid 12) := box30655_5_gram1_run0Rows.map Grid.ofRows
private theorem box30655_5_gram1_run0_eq : (box30655_5_gram0_left.bind (run row30655Orientation.signs 11 0x61433120b3a94396a3956395329521a4926464b953b8)) = box30655_5_gram1_run0 := by decide +kernel

private theorem box30655_5_gram1_run : box30655_5_gram0_left.bind (run row30655Orientation.signs 11 0x61433120b3a94396a3956395329521a4926464b953b8) = box30655_5_gram1_run0 :=
  box30655_5_gram1_run0_eq

private def box30655_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30655Orientation.signs box30655_5_gram1_run0 0 0 4 11 (-175807273459647) false).map Grid.toRows)
private def box30655_5_gram1_left : Option (Grid 12) := box30655_5_gram1_leftRows.map Grid.ofRows
private theorem box30655_5_gram1_left_eq : splitChild? row30655Orientation.signs box30655_5_gram1_run0 0 0 4 11 (-175807273459647) false = box30655_5_gram1_left := by decide +kernel

private def box30655_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30655Orientation.signs box30655_5_gram1_run0 0 0 4 11 (-175807273459647) true).map Grid.toRows)
private def box30655_5_gram1_right : Option (Grid 12) := box30655_5_gram1_rightRows.map Grid.ofRows
private theorem box30655_5_gram1_right_eq : splitChild? row30655Orientation.signs box30655_5_gram1_run0 0 0 4 11 (-175807273459647) true = box30655_5_gram1_right := by decide +kernel

private def box30655_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30655_5_gram1_left.bind (run row30655Orientation.signs 32 0xb287b296b8958295926598639250529882b782a5b8958695639550b39863b05253415041312032104396b296a8b531b5b895a8958695b3956395b09521a4b19492643264986340a2b052a05253415041312042a740a7a2b64396b296529686956395a165916521a492643264a093986370a2a05253415041312042a7a2b6a3964396b296529661b586956395a16521a4b19492643264a09390524052534150414031312042a7a2b64396b29661b5a3956395916521a4b1949264326470425341312042a7a2b64396b29661b5916521a4b1946194926432649154a4b964b954b943b99165))).map Grid.toRows)
private def box30655_5_gram2_run0 : Option (Grid 12) := box30655_5_gram2_run0Rows.map Grid.ofRows
private theorem box30655_5_gram2_run0_eq : (box30655_5_gram1_left.bind (run row30655Orientation.signs 32 0xb287b296b8958295926598639250529882b782a5b8958695639550b39863b05253415041312032104396b296a8b531b5b895a8958695b3956395b09521a4b19492643264986340a2b052a05253415041312042a740a7a2b64396b296529686956395a165916521a492643264a093986370a2a05253415041312042a7a2b6a3964396b296529661b586956395a16521a4b19492643264a09390524052534150414031312042a7a2b64396b29661b5a3956395916521a4b1949264326470425341312042a7a2b64396b29661b5916521a4b1946194926432649154a4b964b954b943b99165)) = box30655_5_gram2_run0 := by decide +kernel

private def box30655_5_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30655_5_gram2_run0.bind (run row30655Orientation.signs 32 0xb287b296b8958295926598639250529882b782a5b8958695639550b39863b05253415041312032104396b296a8b531b5b895a8958695b3956395b09521a4b19492643264986340a2b052a05253415041312042a740a7a2b64396b296529686956395a165916521a492643264a093986370a2a05253415041312042a7a2b6a3964396b296529661b586956395a16521a4b19492643264a093905240525341504140313120))).map Grid.toRows)
private def box30655_5_gram2_run32 : Option (Grid 12) := box30655_5_gram2_run32Rows.map Grid.ofRows
private theorem box30655_5_gram2_run32_eq : (box30655_5_gram2_run0.bind (run row30655Orientation.signs 32 0xb287b296b8958295926598639250529882b782a5b8958695639550b39863b05253415041312032104396b296a8b531b5b895a8958695b3956395b09521a4b19492643264986340a2b052a05253415041312042a740a7a2b64396b296529686956395a165916521a492643264a093986370a2a05253415041312042a7a2b6a3964396b296529661b586956395a16521a4b19492643264a093905240525341504140313120)) = box30655_5_gram2_run32 := by decide +kernel

private def box30655_5_gram2_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30655_5_gram2_run32.bind (run row30655Orientation.signs 32 0xb287b296b8958295926598639250529882b782a5b8958695639550b39863b05253415041312032104396b296a8b531b5b895a8958695b3956395b09521a4b19492643264986340a2b052a05253415041312042a740a7a2b64396b296529686956395a165))).map Grid.toRows)
private def box30655_5_gram2_run64 : Option (Grid 12) := box30655_5_gram2_run64Rows.map Grid.ofRows
private theorem box30655_5_gram2_run64_eq : (box30655_5_gram2_run32.bind (run row30655Orientation.signs 32 0xb287b296b8958295926598639250529882b782a5b8958695639550b39863b05253415041312032104396b296a8b531b5b895a8958695b3956395b09521a4b19492643264986340a2b052a05253415041312042a740a7a2b64396b296529686956395a165)) = box30655_5_gram2_run64 := by decide +kernel

private def box30655_5_gram2_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30655_5_gram2_run64.bind (run row30655Orientation.signs 18 0xb287b296b8958295926598639250529882b782a5b8958695639550b39863b05253415041))).map Grid.toRows)
private def box30655_5_gram2_run96 : Option (Grid 12) := box30655_5_gram2_run96Rows.map Grid.ofRows
private theorem box30655_5_gram2_run96_eq : (box30655_5_gram2_run64.bind (run row30655Orientation.signs 18 0xb287b296b8958295926598639250529882b782a5b8958695639550b39863b05253415041)) = box30655_5_gram2_run96 := by decide +kernel

private theorem box30655_5_gram2_run : box30655_5_gram1_left.bind (run row30655Orientation.signs 114 0xb287b296b8958295926598639250529882b782a5b8958695639550b39863b05253415041312032104396b296a8b531b5b895a8958695b3956395b09521a4b19492643264986340a2b052a05253415041312042a740a7a2b64396b296529686956395a165916521a492643264a093986370a2a05253415041312042a7a2b6a3964396b296529661b586956395a16521a4b19492643264a09390524052534150414031312042a7a2b64396b29661b5a3956395916521a4b1949264326470425341312042a7a2b64396b29661b5916521a4b1946194926432649154a4b964b954b943b99165) = box30655_5_gram2_run96 :=
  run_from_eq row30655Orientation.signs 32 82 0xb287b296b8958295926598639250529882b782a5b8958695639550b39863b05253415041312032104396b296a8b531b5b895a8958695b3956395b09521a4b19492643264986340a2b052a05253415041312042a740a7a2b64396b296529686956395a165916521a492643264a093986370a2a05253415041312042a7a2b6a3964396b296529661b586956395a16521a4b19492643264a09390524052534150414031312042a7a2b64396b29661b5a3956395916521a4b1949264326470425341312042a7a2b64396b29661b5916521a4b1946194926432649154a4b964b954b943b99165 box30655_5_gram2_run0_eq (run_from_eq row30655Orientation.signs 32 50 0xb287b296b8958295926598639250529882b782a5b8958695639550b39863b05253415041312032104396b296a8b531b5b895a8958695b3956395b09521a4b19492643264986340a2b052a05253415041312042a740a7a2b64396b296529686956395a165916521a492643264a093986370a2a05253415041312042a7a2b6a3964396b296529661b586956395a16521a4b19492643264a093905240525341504140313120 box30655_5_gram2_run32_eq (run_from_eq row30655Orientation.signs 32 18 0xb287b296b8958295926598639250529882b782a5b8958695639550b39863b05253415041312032104396b296a8b531b5b895a8958695b3956395b09521a4b19492643264986340a2b052a05253415041312042a740a7a2b64396b296529686956395a165 box30655_5_gram2_run64_eq (box30655_5_gram2_run96_eq)))

def box30655_5_gram2 : Tree 12 := .close 114 0xb287b296b8958295926598639250529882b782a5b8958695639550b39863b05253415041312032104396b296a8b531b5b895a8958695b3956395b09521a4b19492643264986340a2b052a05253415041312042a740a7a2b64396b296529686956395a165916521a492643264a093986370a2a05253415041312042a7a2b6a3964396b296529661b586956395a16521a4b19492643264a09390524052534150414031312042a7a2b64396b29661b5a3956395916521a4b1949264326470425341312042a7a2b64396b29661b5916521a4b1946194926432649154a4b964b954b943b99165
private theorem box30655_5_gram2_checked : box30655_5_gram2.checkToFrom row30655Orientation.signs (fun _ => false) box30655_5_gram1_left = true :=
  Tree.checkToFrom_close_eq box30655_5_gram2_run (by decide +kernel)

private def box30655_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30655_5_gram1_right.bind (run row30655Orientation.signs 32 0xb18781b5b89571a49863b14371a26342a7b143a16451425121303120321042a761b531b58695b3953295a16571a421a4b194a7b15341312042a7a2b64396b29652963296a1b561b531b5b165916571a421a4b194a264926491546143a4b964b954b942b79165))).map Grid.toRows)
private def box30655_5_gram3_run0 : Option (Grid 12) := box30655_5_gram3_run0Rows.map Grid.ofRows
private theorem box30655_5_gram3_run0_eq : (box30655_5_gram1_right.bind (run row30655Orientation.signs 32 0xb18781b5b89571a49863b14371a26342a7b143a16451425121303120321042a761b531b58695b3953295a16571a421a4b194a7b15341312042a7a2b64396b29652963296a1b561b531b5b165916571a421a4b194a264926491546143a4b964b954b942b79165)) = box30655_5_gram3_run0 := by decide +kernel

private def box30655_5_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30655_5_gram3_run0.bind (run row30655Orientation.signs 19 0xb18781b5b89571a49863b14371a26342a7b143a16451425121303120321042a761b531b58695))).map Grid.toRows)
private def box30655_5_gram3_run32 : Option (Grid 12) := box30655_5_gram3_run32Rows.map Grid.ofRows
private theorem box30655_5_gram3_run32_eq : (box30655_5_gram3_run0.bind (run row30655Orientation.signs 19 0xb18781b5b89571a49863b14371a26342a7b143a16451425121303120321042a761b531b58695)) = box30655_5_gram3_run32 := by decide +kernel

private theorem box30655_5_gram3_run : box30655_5_gram1_right.bind (run row30655Orientation.signs 51 0xb18781b5b89571a49863b14371a26342a7b143a16451425121303120321042a761b531b58695b3953295a16571a421a4b194a7b15341312042a7a2b64396b29652963296a1b561b531b5b165916571a421a4b194a264926491546143a4b964b954b942b79165) = box30655_5_gram3_run32 :=
  run_from_eq row30655Orientation.signs 32 19 0xb18781b5b89571a49863b14371a26342a7b143a16451425121303120321042a761b531b58695b3953295a16571a421a4b194a7b15341312042a7a2b64396b29652963296a1b561b531b5b165916571a421a4b194a264926491546143a4b964b954b942b79165 box30655_5_gram3_run0_eq (box30655_5_gram3_run32_eq)

def box30655_5_gram3 : Tree 12 := .close 51 0xb18781b5b89571a49863b14371a26342a7b143a16451425121303120321042a761b531b58695b3953295a16571a421a4b194a7b15341312042a7a2b64396b29652963296a1b561b531b5b165916571a421a4b194a264926491546143a4b964b954b942b79165
private theorem box30655_5_gram3_checked : box30655_5_gram3.checkToFrom row30655Orientation.signs (fun _ => false) box30655_5_gram1_right = true :=
  Tree.checkToFrom_close_eq box30655_5_gram3_run (by decide +kernel)

def box30655_5_gram1 : Tree 12 := .split 11 0x61433120b3a94396a3956395329521a4926464b953b8 4 11 (-175807273459647) box30655_5_gram2 box30655_5_gram3
private theorem box30655_5_gram1_checked : box30655_5_gram1.checkToFrom row30655Orientation.signs (fun _ => false) box30655_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box30655_5_gram1_run box30655_5_gram1_left_eq box30655_5_gram1_right_eq box30655_5_gram2_checked box30655_5_gram3_checked

private def box30655_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30655_5_gram0_right.bind (run row30655Orientation.signs 32 0x63416431312064b932a92187b4964396829681b561b531b5b89563958295b1a471a4b1846184926498636492b451a4b984b964b954b943b953b8529681b5b8958695b174926464b39863))).map Grid.toRows)
private def box30655_5_gram4_run0 : Option (Grid 12) := box30655_5_gram4_run0Rows.map Grid.ofRows
private theorem box30655_5_gram4_run0_eq : (box30655_5_gram0_right.bind (run row30655Orientation.signs 32 0x63416431312064b932a92187b4964396829681b561b531b5b89563958295b1a471a4b1846184926498636492b451a4b984b964b954b943b953b8529681b5b8958695b174926464b39863)) = box30655_5_gram4_run0 := by decide +kernel

private def box30655_5_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30655_5_gram4_run0.bind (run row30655Orientation.signs 5 0x63416431312064b932a9))).map Grid.toRows)
private def box30655_5_gram4_run32 : Option (Grid 12) := box30655_5_gram4_run32Rows.map Grid.ofRows
private theorem box30655_5_gram4_run32_eq : (box30655_5_gram4_run0.bind (run row30655Orientation.signs 5 0x63416431312064b932a9)) = box30655_5_gram4_run32 := by decide +kernel

private theorem box30655_5_gram4_run : box30655_5_gram0_right.bind (run row30655Orientation.signs 37 0x63416431312064b932a92187b4964396829681b561b531b5b89563958295b1a471a4b1846184926498636492b451a4b984b964b954b943b953b8529681b5b8958695b174926464b39863) = box30655_5_gram4_run32 :=
  run_from_eq row30655Orientation.signs 32 5 0x63416431312064b932a92187b4964396829681b561b531b5b89563958295b1a471a4b1846184926498636492b451a4b984b964b954b943b953b8529681b5b8958695b174926464b39863 box30655_5_gram4_run0_eq (box30655_5_gram4_run32_eq)

def box30655_5_gram4 : Tree 12 := .close 37 0x63416431312064b932a92187b4964396829681b561b531b5b89563958295b1a471a4b1846184926498636492b451a4b984b964b954b943b953b8529681b5b8958695b174926464b39863
private theorem box30655_5_gram4_checked : box30655_5_gram4.checkToFrom row30655Orientation.signs (fun _ => false) box30655_5_gram0_right = true :=
  Tree.checkToFrom_close_eq box30655_5_gram4_run (by decide +kernel)

def box30655_5_gram0 : Tree 12 := .split 28 0xb3a9b452549292b653964396b296a3956395b29563a953b8529698b5b895a3959264649295ba63b964a942a795b692a6b1a592a471a471a2 4 11 (-142654561083721) box30655_5_gram1 box30655_5_gram4
private theorem box30655_5_gram0_checked : box30655_5_gram0.checkToFrom row30655Orientation.signs (fun _ => false) box30655_5_start = true :=
  Tree.checkToFrom_split_eq box30655_5_gram0_run box30655_5_gram0_left_eq box30655_5_gram0_right_eq box30655_5_gram1_checked box30655_5_gram4_checked

def box30655_5 : CoherenceTree 12 := .box box30655_5_gram0

theorem box30655_5_checked : box30655_5.withAngles row30655Pattern row30655Orientation.signs row30655Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30655Pattern) (s := row30655Orientation.signs) (cuts := row30655Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box30655_5_gram0)
    box30655_5_start_eq box30655_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
