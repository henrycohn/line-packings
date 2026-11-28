module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box14.Bounds

/-! # Gram checks for row 18909 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box18909_14_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram172_left.bind (run row18909Orientation.signs 2 0x63979083))).map Grid.toRows)
private def box18909_14_gram173_run0 : Option (Grid 12) := box18909_14_gram173_run0Rows.map Grid.ofRows
private theorem box18909_14_gram173_run0_eq : (box18909_14_gram172_left.bind (run row18909Orientation.signs 2 0x63979083)) = box18909_14_gram173_run0 := by decide +kernel

private theorem box18909_14_gram173_run : box18909_14_gram172_left.bind (run row18909Orientation.signs 2 0x63979083) = box18909_14_gram173_run0 :=
  box18909_14_gram173_run0_eq

private def box18909_14_gram173_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram173_run0 0 0 5 9 (129296567795984) false).map Grid.toRows)
private def box18909_14_gram173_left : Option (Grid 12) := box18909_14_gram173_leftRows.map Grid.ofRows
private theorem box18909_14_gram173_left_eq : splitChild? row18909Orientation.signs box18909_14_gram173_run0 0 0 5 9 (129296567795984) false = box18909_14_gram173_left := by decide +kernel

private def box18909_14_gram173_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram173_run0 0 0 5 9 (129296567795984) true).map Grid.toRows)
private def box18909_14_gram173_right : Option (Grid 12) := box18909_14_gram173_rightRows.map Grid.ofRows
private theorem box18909_14_gram173_right_eq : splitChild? row18909Orientation.signs box18909_14_gram173_run0 0 0 5 9 (129296567795984) true = box18909_14_gram173_right := by decide +kernel

private def box18909_14_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram173_left.bind (run row18909Orientation.signs 2 0x91309051))).map Grid.toRows)
private def box18909_14_gram174_run0 : Option (Grid 12) := box18909_14_gram174_run0Rows.map Grid.ofRows
private theorem box18909_14_gram174_run0_eq : (box18909_14_gram173_left.bind (run row18909Orientation.signs 2 0x91309051)) = box18909_14_gram174_run0 := by decide +kernel

private theorem box18909_14_gram174_run : box18909_14_gram173_left.bind (run row18909Orientation.signs 2 0x91309051) = box18909_14_gram174_run0 :=
  box18909_14_gram174_run0_eq

private def box18909_14_gram174_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram174_run0 0 0 3 9 (-164191656871557) false).map Grid.toRows)
private def box18909_14_gram174_left : Option (Grid 12) := box18909_14_gram174_leftRows.map Grid.ofRows
private theorem box18909_14_gram174_left_eq : splitChild? row18909Orientation.signs box18909_14_gram174_run0 0 0 3 9 (-164191656871557) false = box18909_14_gram174_left := by decide +kernel

private def box18909_14_gram174_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram174_run0 0 0 3 9 (-164191656871557) true).map Grid.toRows)
private def box18909_14_gram174_right : Option (Grid 12) := box18909_14_gram174_rightRows.map Grid.ofRows
private theorem box18909_14_gram174_right_eq : splitChild? row18909Orientation.signs box18909_14_gram174_run0 0 0 3 9 (-164191656871557) true = box18909_14_gram174_right := by decide +kernel

private def box18909_14_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram174_left.bind (run row18909Orientation.signs 2 0x98319130))).map Grid.toRows)
private def box18909_14_gram175_run0 : Option (Grid 12) := box18909_14_gram175_run0Rows.map Grid.ofRows
private theorem box18909_14_gram175_run0_eq : (box18909_14_gram174_left.bind (run row18909Orientation.signs 2 0x98319130)) = box18909_14_gram175_run0 := by decide +kernel

private theorem box18909_14_gram175_run : box18909_14_gram174_left.bind (run row18909Orientation.signs 2 0x98319130) = box18909_14_gram175_run0 :=
  box18909_14_gram175_run0_eq

def box18909_14_gram175 : Tree 12 := .close 2 0x98319130
private theorem box18909_14_gram175_checked : box18909_14_gram175.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram174_left = true :=
  Tree.checkToFrom_close_eq box18909_14_gram175_run (by decide +kernel)

private theorem box18909_14_gram176_run : box18909_14_gram174_right.bind (run row18909Orientation.signs 0 0x0) = box18909_14_gram174_right :=
  run_from_zero row18909Orientation.signs 0 box18909_14_gram174_right

private def box18909_14_gram176_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram174_right 0 0 1 9 (72692188739427) false).map Grid.toRows)
private def box18909_14_gram176_left : Option (Grid 12) := box18909_14_gram176_leftRows.map Grid.ofRows
private theorem box18909_14_gram176_left_eq : splitChild? row18909Orientation.signs box18909_14_gram174_right 0 0 1 9 (72692188739427) false = box18909_14_gram176_left := by decide +kernel

private def box18909_14_gram176_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram174_right 0 0 1 9 (72692188739427) true).map Grid.toRows)
private def box18909_14_gram176_right : Option (Grid 12) := box18909_14_gram176_rightRows.map Grid.ofRows
private theorem box18909_14_gram176_right_eq : splitChild? row18909Orientation.signs box18909_14_gram174_right 0 0 1 9 (72692188739427) true = box18909_14_gram176_right := by decide +kernel

private theorem box18909_14_gram177_run : box18909_14_gram176_left.bind (run row18909Orientation.signs 0 0x0) = box18909_14_gram176_left :=
  run_from_zero row18909Orientation.signs 0 box18909_14_gram176_left

private def box18909_14_gram177_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram176_left 0 0 5 9 (100234507419233) false).map Grid.toRows)
private def box18909_14_gram177_left : Option (Grid 12) := box18909_14_gram177_leftRows.map Grid.ofRows
private theorem box18909_14_gram177_left_eq : splitChild? row18909Orientation.signs box18909_14_gram176_left 0 0 5 9 (100234507419233) false = box18909_14_gram177_left := by decide +kernel

private def box18909_14_gram177_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram176_left 0 0 5 9 (100234507419233) true).map Grid.toRows)
private def box18909_14_gram177_right : Option (Grid 12) := box18909_14_gram177_rightRows.map Grid.ofRows
private theorem box18909_14_gram177_right_eq : splitChild? row18909Orientation.signs box18909_14_gram176_left 0 0 5 9 (100234507419233) true = box18909_14_gram177_right := by decide +kernel

private theorem box18909_14_gram178_run : box18909_14_gram177_left.bind (run row18909Orientation.signs 0 0x0) = box18909_14_gram177_left :=
  run_from_zero row18909Orientation.signs 0 box18909_14_gram177_left

private def box18909_14_gram178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram177_left 0 0 3 9 (-141622774436083) false).map Grid.toRows)
private def box18909_14_gram178_left : Option (Grid 12) := box18909_14_gram178_leftRows.map Grid.ofRows
private theorem box18909_14_gram178_left_eq : splitChild? row18909Orientation.signs box18909_14_gram177_left 0 0 3 9 (-141622774436083) false = box18909_14_gram178_left := by decide +kernel

private def box18909_14_gram178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram177_left 0 0 3 9 (-141622774436083) true).map Grid.toRows)
private def box18909_14_gram178_right : Option (Grid 12) := box18909_14_gram178_rightRows.map Grid.ofRows
private theorem box18909_14_gram178_right_eq : splitChild? row18909Orientation.signs box18909_14_gram177_left 0 0 3 9 (-141622774436083) true = box18909_14_gram178_right := by decide +kernel

private def box18909_14_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram178_left.bind (run row18909Orientation.signs 3 0x904343818193))).map Grid.toRows)
private def box18909_14_gram179_run0 : Option (Grid 12) := box18909_14_gram179_run0Rows.map Grid.ofRows
private theorem box18909_14_gram179_run0_eq : (box18909_14_gram178_left.bind (run row18909Orientation.signs 3 0x904343818193)) = box18909_14_gram179_run0 := by decide +kernel

private theorem box18909_14_gram179_run : box18909_14_gram178_left.bind (run row18909Orientation.signs 3 0x904343818193) = box18909_14_gram179_run0 :=
  box18909_14_gram179_run0_eq

def box18909_14_gram179 : Tree 12 := .close 3 0x904343818193
private theorem box18909_14_gram179_checked : box18909_14_gram179.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram178_left = true :=
  Tree.checkToFrom_close_eq box18909_14_gram179_run (by decide +kernel)

private def box18909_14_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram178_right.bind (run row18909Orientation.signs 1 0x8793))).map Grid.toRows)
private def box18909_14_gram180_run0 : Option (Grid 12) := box18909_14_gram180_run0Rows.map Grid.ofRows
private theorem box18909_14_gram180_run0_eq : (box18909_14_gram178_right.bind (run row18909Orientation.signs 1 0x8793)) = box18909_14_gram180_run0 := by decide +kernel

private theorem box18909_14_gram180_run : box18909_14_gram178_right.bind (run row18909Orientation.signs 1 0x8793) = box18909_14_gram180_run0 :=
  box18909_14_gram180_run0_eq

private def box18909_14_gram180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram180_run0 0 0 1 9 (50735275499068) false).map Grid.toRows)
private def box18909_14_gram180_left : Option (Grid 12) := box18909_14_gram180_leftRows.map Grid.ofRows
private theorem box18909_14_gram180_left_eq : splitChild? row18909Orientation.signs box18909_14_gram180_run0 0 0 1 9 (50735275499068) false = box18909_14_gram180_left := by decide +kernel

private def box18909_14_gram180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram180_run0 0 0 1 9 (50735275499068) true).map Grid.toRows)
private def box18909_14_gram180_right : Option (Grid 12) := box18909_14_gram180_rightRows.map Grid.ofRows
private theorem box18909_14_gram180_right_eq : splitChild? row18909Orientation.signs box18909_14_gram180_run0 0 0 1 9 (50735275499068) true = box18909_14_gram180_right := by decide +kernel

private def box18909_14_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram180_left.bind (run row18909Orientation.signs 20 0x605250315397a195759375a18591a971a195a971a1956593a9716390a19581434391905198319031))).map Grid.toRows)
private def box18909_14_gram181_run0 : Option (Grid 12) := box18909_14_gram181_run0Rows.map Grid.ofRows
private theorem box18909_14_gram181_run0_eq : (box18909_14_gram180_left.bind (run row18909Orientation.signs 20 0x605250315397a195759375a18591a971a195a971a1956593a9716390a19581434391905198319031)) = box18909_14_gram181_run0 := by decide +kernel

private theorem box18909_14_gram181_run : box18909_14_gram180_left.bind (run row18909Orientation.signs 20 0x605250315397a195759375a18591a971a195a971a1956593a9716390a19581434391905198319031) = box18909_14_gram181_run0 :=
  box18909_14_gram181_run0_eq

private def box18909_14_gram181_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram181_run0 0 0 5 9 (85703477230858) false).map Grid.toRows)
private def box18909_14_gram181_left : Option (Grid 12) := box18909_14_gram181_leftRows.map Grid.ofRows
private theorem box18909_14_gram181_left_eq : splitChild? row18909Orientation.signs box18909_14_gram181_run0 0 0 5 9 (85703477230858) false = box18909_14_gram181_left := by decide +kernel

private def box18909_14_gram181_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram181_run0 0 0 5 9 (85703477230858) true).map Grid.toRows)
private def box18909_14_gram181_right : Option (Grid 12) := box18909_14_gram181_rightRows.map Grid.ofRows
private theorem box18909_14_gram181_right_eq : splitChild? row18909Orientation.signs box18909_14_gram181_run0 0 0 5 9 (85703477230858) true = box18909_14_gram181_right := by decide +kernel

private def box18909_14_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram181_left.bind (run row18909Orientation.signs 32 0x761061bab198b172a6b1b7a170a1b7916071b961b192a0526052a6917691b291a971b961b19892a5a1956195729370939853925321536532a971b961a95190518531503121303210b1985397b98672a586956395a19561957593985321536532a971854185312130321053976395759321538143653275a143802130321053976395a195759321536152653275a1a291a971a95140512130321053976395b195a19575932153653275a15491a97192516390))).map Grid.toRows)
private def box18909_14_gram182_run0 : Option (Grid 12) := box18909_14_gram182_run0Rows.map Grid.ofRows
private theorem box18909_14_gram182_run0_eq : (box18909_14_gram181_left.bind (run row18909Orientation.signs 32 0x761061bab198b172a6b1b7a170a1b7916071b961b192a0526052a6917691b291a971b961b19892a5a1956195729370939853925321536532a971b961a95190518531503121303210b1985397b98672a586956395a19561957593985321536532a971854185312130321053976395759321538143653275a143802130321053976395a195759321536152653275a1a291a971a95140512130321053976395b195a19575932153653275a15491a97192516390)) = box18909_14_gram182_run0 := by decide +kernel

private def box18909_14_gram182_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram182_run0.bind (run row18909Orientation.signs 32 0x761061bab198b172a6b1b7a170a1b7916071b961b192a0526052a6917691b291a971b961b19892a5a1956195729370939853925321536532a971b961a95190518531503121303210b1985397b98672a586956395a19561957593985321536532a97185418531213032105397639575932153))).map Grid.toRows)
private def box18909_14_gram182_run32 : Option (Grid 12) := box18909_14_gram182_run32Rows.map Grid.ofRows
private theorem box18909_14_gram182_run32_eq : (box18909_14_gram182_run0.bind (run row18909Orientation.signs 32 0x761061bab198b172a6b1b7a170a1b7916071b961b192a0526052a6917691b291a971b961b19892a5a1956195729370939853925321536532a971b961a95190518531503121303210b1985397b98672a586956395a19561957593985321536532a97185418531213032105397639575932153)) = box18909_14_gram182_run32 := by decide +kernel

private def box18909_14_gram182_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram182_run32.bind (run row18909Orientation.signs 25 0x761061bab198b172a6b1b7a170a1b7916071b961b192a0526052a6917691b291a971b961b19892a5a1956195729370939853))).map Grid.toRows)
private def box18909_14_gram182_run64 : Option (Grid 12) := box18909_14_gram182_run64Rows.map Grid.ofRows
private theorem box18909_14_gram182_run64_eq : (box18909_14_gram182_run32.bind (run row18909Orientation.signs 25 0x761061bab198b172a6b1b7a170a1b7916071b961b192a0526052a6917691b291a971b961b19892a5a1956195729370939853)) = box18909_14_gram182_run64 := by decide +kernel

private theorem box18909_14_gram182_run : box18909_14_gram181_left.bind (run row18909Orientation.signs 89 0x761061bab198b172a6b1b7a170a1b7916071b961b192a0526052a6917691b291a971b961b19892a5a1956195729370939853925321536532a971b961a95190518531503121303210b1985397b98672a586956395a19561957593985321536532a971854185312130321053976395759321538143653275a143802130321053976395a195759321536152653275a1a291a971a95140512130321053976395b195a19575932153653275a15491a97192516390) = box18909_14_gram182_run64 :=
  run_from_eq row18909Orientation.signs 32 57 0x761061bab198b172a6b1b7a170a1b7916071b961b192a0526052a6917691b291a971b961b19892a5a1956195729370939853925321536532a971b961a95190518531503121303210b1985397b98672a586956395a19561957593985321536532a971854185312130321053976395759321538143653275a143802130321053976395a195759321536152653275a1a291a971a95140512130321053976395b195a19575932153653275a15491a97192516390 box18909_14_gram182_run0_eq (run_from_eq row18909Orientation.signs 32 25 0x761061bab198b172a6b1b7a170a1b7916071b961b192a0526052a6917691b291a971b961b19892a5a1956195729370939853925321536532a971b961a95190518531503121303210b1985397b98672a586956395a19561957593985321536532a97185418531213032105397639575932153 box18909_14_gram182_run32_eq (box18909_14_gram182_run64_eq))

def box18909_14_gram182 : Tree 12 := .close 89 0x761061bab198b172a6b1b7a170a1b7916071b961b192a0526052a6917691b291a971b961b19892a5a1956195729370939853925321536532a971b961a95190518531503121303210b1985397b98672a586956395a19561957593985321536532a971854185312130321053976395759321538143653275a143802130321053976395a195759321536152653275a1a291a971a95140512130321053976395b195a19575932153653275a15491a97192516390
private theorem box18909_14_gram182_checked : box18909_14_gram182.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram181_left = true :=
  Tree.checkToFrom_close_eq box18909_14_gram182_run (by decide +kernel)

private def box18909_14_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram181_right.bind (run row18909Orientation.signs 7 0x312032a5a231a3975397a195a951))).map Grid.toRows)
private def box18909_14_gram183_run0 : Option (Grid 12) := box18909_14_gram183_run0Rows.map Grid.ofRows
private theorem box18909_14_gram183_run0_eq : (box18909_14_gram181_right.bind (run row18909Orientation.signs 7 0x312032a5a231a3975397a195a951)) = box18909_14_gram183_run0 := by decide +kernel

private theorem box18909_14_gram183_run : box18909_14_gram181_right.bind (run row18909Orientation.signs 7 0x312032a5a231a3975397a195a951) = box18909_14_gram183_run0 :=
  box18909_14_gram183_run0_eq

def box18909_14_gram183 : Tree 12 := .close 7 0x312032a5a231a3975397a195a951
private theorem box18909_14_gram183_checked : box18909_14_gram183.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram181_right = true :=
  Tree.checkToFrom_close_eq box18909_14_gram183_run (by decide +kernel)

def box18909_14_gram181 : Tree 12 := .split 20 0x605250315397a195759375a18591a971a195a971a1956593a9716390a19581434391905198319031 5 9 (85703477230858) box18909_14_gram182 box18909_14_gram183
private theorem box18909_14_gram181_checked : box18909_14_gram181.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram180_left = true :=
  Tree.checkToFrom_split_eq box18909_14_gram181_run box18909_14_gram181_left_eq box18909_14_gram181_right_eq box18909_14_gram182_checked box18909_14_gram183_checked

private def box18909_14_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram180_right.bind (run row18909Orientation.signs 32 0x215363916071213032106194215376916451213032106194215361526532645163906071213032106194215361526532769164516390213032106194607464532153615265327691769063904380213032106195708321536152605265324051543180315031639021303210a3978193709321537491549153914391a97190519031))).map Grid.toRows)
private def box18909_14_gram184_run0 : Option (Grid 12) := box18909_14_gram184_run0Rows.map Grid.ofRows
private theorem box18909_14_gram184_run0_eq : (box18909_14_gram180_right.bind (run row18909Orientation.signs 32 0x215363916071213032106194215376916451213032106194215361526532645163906071213032106194215361526532769164516390213032106194607464532153615265327691769063904380213032106195708321536152605265324051543180315031639021303210a3978193709321537491549153914391a97190519031)) = box18909_14_gram184_run0 := by decide +kernel

private def box18909_14_gram184_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram184_run0.bind (run row18909Orientation.signs 32 0x215363916071213032106194215376916451213032106194215361526532645163906071213032106194215361526532769164516390213032106194607464532153))).map Grid.toRows)
private def box18909_14_gram184_run32 : Option (Grid 12) := box18909_14_gram184_run32Rows.map Grid.ofRows
private theorem box18909_14_gram184_run32_eq : (box18909_14_gram184_run0.bind (run row18909Orientation.signs 32 0x215363916071213032106194215376916451213032106194215361526532645163906071213032106194215361526532769164516390213032106194607464532153)) = box18909_14_gram184_run32 := by decide +kernel

private def box18909_14_gram184_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram184_run32.bind (run row18909Orientation.signs 1 0x2153))).map Grid.toRows)
private def box18909_14_gram184_run64 : Option (Grid 12) := box18909_14_gram184_run64Rows.map Grid.ofRows
private theorem box18909_14_gram184_run64_eq : (box18909_14_gram184_run32.bind (run row18909Orientation.signs 1 0x2153)) = box18909_14_gram184_run64 := by decide +kernel

private theorem box18909_14_gram184_run : box18909_14_gram180_right.bind (run row18909Orientation.signs 65 0x215363916071213032106194215376916451213032106194215361526532645163906071213032106194215361526532769164516390213032106194607464532153615265327691769063904380213032106195708321536152605265324051543180315031639021303210a3978193709321537491549153914391a97190519031) = box18909_14_gram184_run64 :=
  run_from_eq row18909Orientation.signs 32 33 0x215363916071213032106194215376916451213032106194215361526532645163906071213032106194215361526532769164516390213032106194607464532153615265327691769063904380213032106195708321536152605265324051543180315031639021303210a3978193709321537491549153914391a97190519031 box18909_14_gram184_run0_eq (run_from_eq row18909Orientation.signs 32 1 0x215363916071213032106194215376916451213032106194215361526532645163906071213032106194215361526532769164516390213032106194607464532153 box18909_14_gram184_run32_eq (box18909_14_gram184_run64_eq))

private def box18909_14_gram184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram184_run64 0 0 5 9 (85703477230858) false).map Grid.toRows)
private def box18909_14_gram184_left : Option (Grid 12) := box18909_14_gram184_leftRows.map Grid.ofRows
private theorem box18909_14_gram184_left_eq : splitChild? row18909Orientation.signs box18909_14_gram184_run64 0 0 5 9 (85703477230858) false = box18909_14_gram184_left := by decide +kernel

private def box18909_14_gram184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram184_run64 0 0 5 9 (85703477230858) true).map Grid.toRows)
private def box18909_14_gram184_right : Option (Grid 12) := box18909_14_gram184_rightRows.map Grid.ofRows
private theorem box18909_14_gram184_right_eq : splitChild? row18909Orientation.signs box18909_14_gram184_run64 0 0 5 9 (85703477230858) true = box18909_14_gram184_right := by decide +kernel

private def box18909_14_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram184_left.bind (run row18909Orientation.signs 20 0x65306310619550626052653265916071503132107695639561957593215365327591539163903210))).map Grid.toRows)
private def box18909_14_gram185_run0 : Option (Grid 12) := box18909_14_gram185_run0Rows.map Grid.ofRows
private theorem box18909_14_gram185_run0_eq : (box18909_14_gram184_left.bind (run row18909Orientation.signs 20 0x65306310619550626052653265916071503132107695639561957593215365327591539163903210)) = box18909_14_gram185_run0 := by decide +kernel

private theorem box18909_14_gram185_run : box18909_14_gram184_left.bind (run row18909Orientation.signs 20 0x65306310619550626052653265916071503132107695639561957593215365327591539163903210) = box18909_14_gram185_run0 :=
  box18909_14_gram185_run0_eq

def box18909_14_gram185 : Tree 12 := .close 20 0x65306310619550626052653265916071503132107695639561957593215365327591539163903210
private theorem box18909_14_gram185_checked : box18909_14_gram185.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram184_left = true :=
  Tree.checkToFrom_close_eq box18909_14_gram185_run (by decide +kernel)

private def box18909_14_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram184_right.bind (run row18909Orientation.signs 32 0x98b0b980b0a990b8b065a973b06260526532b291b9619261605121a061706350a310b198b98692a5869576959853a05260526532905150316390a210321053972153605275a1a03150315397a195a95375a1a971a051a395a195a9718541a231b195a195a975759375915491))).map Grid.toRows)
private def box18909_14_gram186_run0 : Option (Grid 12) := box18909_14_gram186_run0Rows.map Grid.ofRows
private theorem box18909_14_gram186_run0_eq : (box18909_14_gram184_right.bind (run row18909Orientation.signs 32 0x98b0b980b0a990b8b065a973b06260526532b291b9619261605121a061706350a310b198b98692a5869576959853a05260526532905150316390a210321053972153605275a1a03150315397a195a95375a1a971a051a395a195a9718541a231b195a195a975759375915491)) = box18909_14_gram186_run0 := by decide +kernel

private def box18909_14_gram186_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram186_run0.bind (run row18909Orientation.signs 22 0x98b0b980b0a990b8b065a973b06260526532b291b9619261605121a061706350a310b198b98692a586957695))).map Grid.toRows)
private def box18909_14_gram186_run32 : Option (Grid 12) := box18909_14_gram186_run32Rows.map Grid.ofRows
private theorem box18909_14_gram186_run32_eq : (box18909_14_gram186_run0.bind (run row18909Orientation.signs 22 0x98b0b980b0a990b8b065a973b06260526532b291b9619261605121a061706350a310b198b98692a586957695)) = box18909_14_gram186_run32 := by decide +kernel

private theorem box18909_14_gram186_run : box18909_14_gram184_right.bind (run row18909Orientation.signs 54 0x98b0b980b0a990b8b065a973b06260526532b291b9619261605121a061706350a310b198b98692a5869576959853a05260526532905150316390a210321053972153605275a1a03150315397a195a95375a1a971a051a395a195a9718541a231b195a195a975759375915491) = box18909_14_gram186_run32 :=
  run_from_eq row18909Orientation.signs 32 22 0x98b0b980b0a990b8b065a973b06260526532b291b9619261605121a061706350a310b198b98692a5869576959853a05260526532905150316390a210321053972153605275a1a03150315397a195a95375a1a971a051a395a195a9718541a231b195a195a975759375915491 box18909_14_gram186_run0_eq (box18909_14_gram186_run32_eq)

def box18909_14_gram186 : Tree 12 := .close 54 0x98b0b980b0a990b8b065a973b06260526532b291b9619261605121a061706350a310b198b98692a5869576959853a05260526532905150316390a210321053972153605275a1a03150315397a195a95375a1a971a051a395a195a9718541a231b195a195a975759375915491
private theorem box18909_14_gram186_checked : box18909_14_gram186.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram184_right = true :=
  Tree.checkToFrom_close_eq box18909_14_gram186_run (by decide +kernel)

def box18909_14_gram184 : Tree 12 := .split 65 0x215363916071213032106194215376916451213032106194215361526532645163906071213032106194215361526532769164516390213032106194607464532153615265327691769063904380213032106195708321536152605265324051543180315031639021303210a3978193709321537491549153914391a97190519031 5 9 (85703477230858) box18909_14_gram185 box18909_14_gram186
private theorem box18909_14_gram184_checked : box18909_14_gram184.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram180_right = true :=
  Tree.checkToFrom_split_eq box18909_14_gram184_run box18909_14_gram184_left_eq box18909_14_gram184_right_eq box18909_14_gram185_checked box18909_14_gram186_checked

def box18909_14_gram180 : Tree 12 := .split 1 0x8793 1 9 (50735275499068) box18909_14_gram181 box18909_14_gram184
private theorem box18909_14_gram180_checked : box18909_14_gram180.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram178_right = true :=
  Tree.checkToFrom_split_eq box18909_14_gram180_run box18909_14_gram180_left_eq box18909_14_gram180_right_eq box18909_14_gram181_checked box18909_14_gram184_checked

def box18909_14_gram178 : Tree 12 := .split 0 0x0 3 9 (-141622774436083) box18909_14_gram179 box18909_14_gram180
private theorem box18909_14_gram178_checked : box18909_14_gram178.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram177_left = true :=
  Tree.checkToFrom_split_eq box18909_14_gram178_run box18909_14_gram178_left_eq box18909_14_gram178_right_eq box18909_14_gram179_checked box18909_14_gram180_checked

private theorem box18909_14_gram187_run : box18909_14_gram177_right.bind (run row18909Orientation.signs 0 0x0) = box18909_14_gram177_right :=
  run_from_zero row18909Orientation.signs 0 box18909_14_gram177_right

private def box18909_14_gram187_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram177_right 0 0 3 9 (-141622774436083) false).map Grid.toRows)
private def box18909_14_gram187_left : Option (Grid 12) := box18909_14_gram187_leftRows.map Grid.ofRows
private theorem box18909_14_gram187_left_eq : splitChild? row18909Orientation.signs box18909_14_gram177_right 0 0 3 9 (-141622774436083) false = box18909_14_gram187_left := by decide +kernel

private def box18909_14_gram187_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram177_right 0 0 3 9 (-141622774436083) true).map Grid.toRows)
private def box18909_14_gram187_right : Option (Grid 12) := box18909_14_gram187_rightRows.map Grid.ofRows
private theorem box18909_14_gram187_right_eq : splitChild? row18909Orientation.signs box18909_14_gram177_right 0 0 3 9 (-141622774436083) true = box18909_14_gram187_right := by decide +kernel

private def box18909_14_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram187_left.bind (run row18909Orientation.signs 3 0x904343818193))).map Grid.toRows)
private def box18909_14_gram188_run0 : Option (Grid 12) := box18909_14_gram188_run0Rows.map Grid.ofRows
private theorem box18909_14_gram188_run0_eq : (box18909_14_gram187_left.bind (run row18909Orientation.signs 3 0x904343818193)) = box18909_14_gram188_run0 := by decide +kernel

private theorem box18909_14_gram188_run : box18909_14_gram187_left.bind (run row18909Orientation.signs 3 0x904343818193) = box18909_14_gram188_run0 :=
  box18909_14_gram188_run0_eq

def box18909_14_gram188 : Tree 12 := .close 3 0x904343818193
private theorem box18909_14_gram188_checked : box18909_14_gram188.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram187_left = true :=
  Tree.checkToFrom_close_eq box18909_14_gram188_run (by decide +kernel)

private def box18909_14_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram187_right.bind (run row18909Orientation.signs 15 0xa195a971a951a195a971a951a195a971a951a195a971a9517251a1957593))).map Grid.toRows)
private def box18909_14_gram189_run0 : Option (Grid 12) := box18909_14_gram189_run0Rows.map Grid.ofRows
private theorem box18909_14_gram189_run0_eq : (box18909_14_gram187_right.bind (run row18909Orientation.signs 15 0xa195a971a951a195a971a951a195a971a951a195a971a9517251a1957593)) = box18909_14_gram189_run0 := by decide +kernel

private theorem box18909_14_gram189_run : box18909_14_gram187_right.bind (run row18909Orientation.signs 15 0xa195a971a951a195a971a951a195a971a951a195a971a9517251a1957593) = box18909_14_gram189_run0 :=
  box18909_14_gram189_run0_eq

private def box18909_14_gram189_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram189_run0 0 0 1 9 (50735275499068) false).map Grid.toRows)
private def box18909_14_gram189_left : Option (Grid 12) := box18909_14_gram189_leftRows.map Grid.ofRows
private theorem box18909_14_gram189_left_eq : splitChild? row18909Orientation.signs box18909_14_gram189_run0 0 0 1 9 (50735275499068) false = box18909_14_gram189_left := by decide +kernel

private def box18909_14_gram189_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram189_run0 0 0 1 9 (50735275499068) true).map Grid.toRows)
private def box18909_14_gram189_right : Option (Grid 12) := box18909_14_gram189_rightRows.map Grid.ofRows
private theorem box18909_14_gram189_right_eq : splitChild? row18909Orientation.signs box18909_14_gram189_run0 0 0 1 9 (50735275499068) true = box18909_14_gram189_right := by decide +kernel

private def box18909_14_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram189_left.bind (run row18909Orientation.signs 16 0x10a3a352a052a291a971a03121303210a397a1952195a052a291a971a9519251))).map Grid.toRows)
private def box18909_14_gram190_run0 : Option (Grid 12) := box18909_14_gram190_run0Rows.map Grid.ofRows
private theorem box18909_14_gram190_run0_eq : (box18909_14_gram189_left.bind (run row18909Orientation.signs 16 0x10a3a352a052a291a971a03121303210a397a1952195a052a291a971a9519251)) = box18909_14_gram190_run0 := by decide +kernel

private theorem box18909_14_gram190_run : box18909_14_gram189_left.bind (run row18909Orientation.signs 16 0x10a3a352a052a291a971a03121303210a397a1952195a052a291a971a9519251) = box18909_14_gram190_run0 :=
  box18909_14_gram190_run0_eq

def box18909_14_gram190 : Tree 12 := .close 16 0x10a3a352a052a291a971a03121303210a397a1952195a052a291a971a9519251
private theorem box18909_14_gram190_checked : box18909_14_gram190.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram189_left = true :=
  Tree.checkToFrom_close_eq box18909_14_gram190_run (by decide +kernel)

private def box18909_14_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram189_right.bind (run row18909Orientation.signs 31 0x312032a5a210a397a951a031a3975397a195a9532153a05275a1a971a271a9515031a397539772a5a1957293925375a1a971a951a231a397a195a971a951))).map Grid.toRows)
private def box18909_14_gram191_run0 : Option (Grid 12) := box18909_14_gram191_run0Rows.map Grid.ofRows
private theorem box18909_14_gram191_run0_eq : (box18909_14_gram189_right.bind (run row18909Orientation.signs 31 0x312032a5a210a397a951a031a3975397a195a9532153a05275a1a971a271a9515031a397539772a5a1957293925375a1a971a951a231a397a195a971a951)) = box18909_14_gram191_run0 := by decide +kernel

private theorem box18909_14_gram191_run : box18909_14_gram189_right.bind (run row18909Orientation.signs 31 0x312032a5a210a397a951a031a3975397a195a9532153a05275a1a971a271a9515031a397539772a5a1957293925375a1a971a951a231a397a195a971a951) = box18909_14_gram191_run0 :=
  box18909_14_gram191_run0_eq

def box18909_14_gram191 : Tree 12 := .close 31 0x312032a5a210a397a951a031a3975397a195a9532153a05275a1a971a271a9515031a397539772a5a1957293925375a1a971a951a231a397a195a971a951
private theorem box18909_14_gram191_checked : box18909_14_gram191.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram189_right = true :=
  Tree.checkToFrom_close_eq box18909_14_gram191_run (by decide +kernel)

def box18909_14_gram189 : Tree 12 := .split 15 0xa195a971a951a195a971a951a195a971a951a195a971a9517251a1957593 1 9 (50735275499068) box18909_14_gram190 box18909_14_gram191
private theorem box18909_14_gram189_checked : box18909_14_gram189.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram187_right = true :=
  Tree.checkToFrom_split_eq box18909_14_gram189_run box18909_14_gram189_left_eq box18909_14_gram189_right_eq box18909_14_gram190_checked box18909_14_gram191_checked

def box18909_14_gram187 : Tree 12 := .split 0 0x0 3 9 (-141622774436083) box18909_14_gram188 box18909_14_gram189
private theorem box18909_14_gram187_checked : box18909_14_gram187.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram177_right = true :=
  Tree.checkToFrom_split_eq box18909_14_gram187_run box18909_14_gram187_left_eq box18909_14_gram187_right_eq box18909_14_gram188_checked box18909_14_gram189_checked

def box18909_14_gram177 : Tree 12 := .split 0 0x0 5 9 (100234507419233) box18909_14_gram178 box18909_14_gram187
private theorem box18909_14_gram177_checked : box18909_14_gram177.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram176_left = true :=
  Tree.checkToFrom_split_eq box18909_14_gram177_run box18909_14_gram177_left_eq box18909_14_gram177_right_eq box18909_14_gram178_checked box18909_14_gram187_checked

private def box18909_14_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram176_right.bind (run row18909Orientation.signs 32 0xa2535362a352653253919381a2716390729032902170913072a56395a195a9757593a293709371839253874375a187915391938143819081a971983191303210a397a195819321535391a971935195319031))).map Grid.toRows)
private def box18909_14_gram192_run0 : Option (Grid 12) := box18909_14_gram192_run0Rows.map Grid.ofRows
private theorem box18909_14_gram192_run0_eq : (box18909_14_gram176_right.bind (run row18909Orientation.signs 32 0xa2535362a352653253919381a2716390729032902170913072a56395a195a9757593a293709371839253874375a187915391938143819081a971983191303210a397a195819321535391a971935195319031)) = box18909_14_gram192_run0 := by decide +kernel

private def box18909_14_gram192_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram192_run0.bind (run row18909Orientation.signs 9 0xa2535362a352653253919381a27163907290))).map Grid.toRows)
private def box18909_14_gram192_run32 : Option (Grid 12) := box18909_14_gram192_run32Rows.map Grid.ofRows
private theorem box18909_14_gram192_run32_eq : (box18909_14_gram192_run0.bind (run row18909Orientation.signs 9 0xa2535362a352653253919381a27163907290)) = box18909_14_gram192_run32 := by decide +kernel

private theorem box18909_14_gram192_run : box18909_14_gram176_right.bind (run row18909Orientation.signs 41 0xa2535362a352653253919381a2716390729032902170913072a56395a195a9757593a293709371839253874375a187915391938143819081a971983191303210a397a195819321535391a971935195319031) = box18909_14_gram192_run32 :=
  run_from_eq row18909Orientation.signs 32 9 0xa2535362a352653253919381a2716390729032902170913072a56395a195a9757593a293709371839253874375a187915391938143819081a971983191303210a397a195819321535391a971935195319031 box18909_14_gram192_run0_eq (box18909_14_gram192_run32_eq)

def box18909_14_gram192 : Tree 12 := .close 41 0xa2535362a352653253919381a2716390729032902170913072a56395a195a9757593a293709371839253874375a187915391938143819081a971983191303210a397a195819321535391a971935195319031
private theorem box18909_14_gram192_checked : box18909_14_gram192.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram176_right = true :=
  Tree.checkToFrom_close_eq box18909_14_gram192_run (by decide +kernel)

def box18909_14_gram176 : Tree 12 := .split 0 0x0 1 9 (72692188739427) box18909_14_gram177 box18909_14_gram192
private theorem box18909_14_gram176_checked : box18909_14_gram176.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram174_right = true :=
  Tree.checkToFrom_split_eq box18909_14_gram176_run box18909_14_gram176_left_eq box18909_14_gram176_right_eq box18909_14_gram177_checked box18909_14_gram192_checked

def box18909_14_gram174 : Tree 12 := .split 2 0x91309051 3 9 (-164191656871557) box18909_14_gram175 box18909_14_gram176
private theorem box18909_14_gram174_checked : box18909_14_gram174.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram173_left = true :=
  Tree.checkToFrom_split_eq box18909_14_gram174_run box18909_14_gram174_left_eq box18909_14_gram174_right_eq box18909_14_gram175_checked box18909_14_gram176_checked

private def box18909_14_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram173_right.bind (run row18909Orientation.signs 1 0x6395))).map Grid.toRows)
private def box18909_14_gram193_run0 : Option (Grid 12) := box18909_14_gram193_run0Rows.map Grid.ofRows
private theorem box18909_14_gram193_run0_eq : (box18909_14_gram173_right.bind (run row18909Orientation.signs 1 0x6395)) = box18909_14_gram193_run0 := by decide +kernel

private theorem box18909_14_gram193_run : box18909_14_gram173_right.bind (run row18909Orientation.signs 1 0x6395) = box18909_14_gram193_run0 :=
  box18909_14_gram193_run0_eq

private def box18909_14_gram193_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram193_run0 0 0 3 9 (-164191656871557) false).map Grid.toRows)
private def box18909_14_gram193_left : Option (Grid 12) := box18909_14_gram193_leftRows.map Grid.ofRows
private theorem box18909_14_gram193_left_eq : splitChild? row18909Orientation.signs box18909_14_gram193_run0 0 0 3 9 (-164191656871557) false = box18909_14_gram193_left := by decide +kernel

private def box18909_14_gram193_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram193_run0 0 0 3 9 (-164191656871557) true).map Grid.toRows)
private def box18909_14_gram193_right : Option (Grid 12) := box18909_14_gram193_rightRows.map Grid.ofRows
private theorem box18909_14_gram193_right_eq : splitChild? row18909Orientation.signs box18909_14_gram193_run0 0 0 3 9 (-164191656871557) true = box18909_14_gram193_right := by decide +kernel

private def box18909_14_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram193_left.bind (run row18909Orientation.signs 2 0x98319130))).map Grid.toRows)
private def box18909_14_gram194_run0 : Option (Grid 12) := box18909_14_gram194_run0Rows.map Grid.ofRows
private theorem box18909_14_gram194_run0_eq : (box18909_14_gram193_left.bind (run row18909Orientation.signs 2 0x98319130)) = box18909_14_gram194_run0 := by decide +kernel

private theorem box18909_14_gram194_run : box18909_14_gram193_left.bind (run row18909Orientation.signs 2 0x98319130) = box18909_14_gram194_run0 :=
  box18909_14_gram194_run0_eq

def box18909_14_gram194 : Tree 12 := .close 2 0x98319130
private theorem box18909_14_gram194_checked : box18909_14_gram194.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram193_left = true :=
  Tree.checkToFrom_close_eq box18909_14_gram194_run (by decide +kernel)

private def box18909_14_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram193_right.bind (run row18909Orientation.signs 2 0x91309532))).map Grid.toRows)
private def box18909_14_gram195_run0 : Option (Grid 12) := box18909_14_gram195_run0Rows.map Grid.ofRows
private theorem box18909_14_gram195_run0_eq : (box18909_14_gram193_right.bind (run row18909Orientation.signs 2 0x91309532)) = box18909_14_gram195_run0 := by decide +kernel

private theorem box18909_14_gram195_run : box18909_14_gram193_right.bind (run row18909Orientation.signs 2 0x91309532) = box18909_14_gram195_run0 :=
  box18909_14_gram195_run0_eq

private def box18909_14_gram195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram195_run0 0 0 1 9 (72454743972390) false).map Grid.toRows)
private def box18909_14_gram195_left : Option (Grid 12) := box18909_14_gram195_leftRows.map Grid.ofRows
private theorem box18909_14_gram195_left_eq : splitChild? row18909Orientation.signs box18909_14_gram195_run0 0 0 1 9 (72454743972390) false = box18909_14_gram195_left := by decide +kernel

private def box18909_14_gram195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram195_run0 0 0 1 9 (72454743972390) true).map Grid.toRows)
private def box18909_14_gram195_right : Option (Grid 12) := box18909_14_gram195_rightRows.map Grid.ofRows
private theorem box18909_14_gram195_right_eq : splitChild? row18909Orientation.signs box18909_14_gram195_run0 0 0 1 9 (72454743972390) true = box18909_14_gram195_right := by decide +kernel

private def box18909_14_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram195_left.bind (run row18909Orientation.signs 26 0x32a5a265a6535362653263203210a3972153536260526591a95150212130632061203210a19521959532a951213032102195a175))).map Grid.toRows)
private def box18909_14_gram196_run0 : Option (Grid 12) := box18909_14_gram196_run0Rows.map Grid.ofRows
private theorem box18909_14_gram196_run0_eq : (box18909_14_gram195_left.bind (run row18909Orientation.signs 26 0x32a5a265a6535362653263203210a3972153536260526591a95150212130632061203210a19521959532a951213032102195a175)) = box18909_14_gram196_run0 := by decide +kernel

private theorem box18909_14_gram196_run : box18909_14_gram195_left.bind (run row18909Orientation.signs 26 0x32a5a265a6535362653263203210a3972153536260526591a95150212130632061203210a19521959532a951213032102195a175) = box18909_14_gram196_run0 :=
  box18909_14_gram196_run0_eq

def box18909_14_gram196 : Tree 12 := .close 26 0x32a5a265a6535362653263203210a3972153536260526591a95150212130632061203210a19521959532a951213032102195a175
private theorem box18909_14_gram196_checked : box18909_14_gram196.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram195_left = true :=
  Tree.checkToFrom_close_eq box18909_14_gram196_run (by decide +kernel)

private def box18909_14_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram195_right.bind (run row18909Orientation.signs 28 0x40b8b498b0626052b291508185419831543140319130b198b986869460935491938143819251983190318031869063909130819398319031))).map Grid.toRows)
private def box18909_14_gram197_run0 : Option (Grid 12) := box18909_14_gram197_run0Rows.map Grid.ofRows
private theorem box18909_14_gram197_run0_eq : (box18909_14_gram195_right.bind (run row18909Orientation.signs 28 0x40b8b498b0626052b291508185419831543140319130b198b986869460935491938143819251983190318031869063909130819398319031)) = box18909_14_gram197_run0 := by decide +kernel

private theorem box18909_14_gram197_run : box18909_14_gram195_right.bind (run row18909Orientation.signs 28 0x40b8b498b0626052b291508185419831543140319130b198b986869460935491938143819251983190318031869063909130819398319031) = box18909_14_gram197_run0 :=
  box18909_14_gram197_run0_eq

def box18909_14_gram197 : Tree 12 := .close 28 0x40b8b498b0626052b291508185419831543140319130b198b986869460935491938143819251983190318031869063909130819398319031
private theorem box18909_14_gram197_checked : box18909_14_gram197.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram195_right = true :=
  Tree.checkToFrom_close_eq box18909_14_gram197_run (by decide +kernel)

def box18909_14_gram195 : Tree 12 := .split 2 0x91309532 1 9 (72454743972390) box18909_14_gram196 box18909_14_gram197
private theorem box18909_14_gram195_checked : box18909_14_gram195.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram193_right = true :=
  Tree.checkToFrom_split_eq box18909_14_gram195_run box18909_14_gram195_left_eq box18909_14_gram195_right_eq box18909_14_gram196_checked box18909_14_gram197_checked

def box18909_14_gram193 : Tree 12 := .split 1 0x6395 3 9 (-164191656871557) box18909_14_gram194 box18909_14_gram195
private theorem box18909_14_gram193_checked : box18909_14_gram193.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram173_right = true :=
  Tree.checkToFrom_split_eq box18909_14_gram193_run box18909_14_gram193_left_eq box18909_14_gram193_right_eq box18909_14_gram194_checked box18909_14_gram195_checked

def box18909_14_gram173 : Tree 12 := .split 2 0x63979083 5 9 (129296567795984) box18909_14_gram174 box18909_14_gram193
theorem box18909_14_gram173_checked : box18909_14_gram173.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram172_left = true :=
  Tree.checkToFrom_split_eq box18909_14_gram173_run box18909_14_gram173_left_eq box18909_14_gram173_right_eq box18909_14_gram174_checked box18909_14_gram193_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
