module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box27.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box27.Bounds

/-! # Gram checks for row 27686 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_27_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram118_left.bind (run row27686Orientation.signs 1 0x75a3))).map Grid.toRows)
private def box27686_27_gram119_run0 : Option (Grid 12) := box27686_27_gram119_run0Rows.map Grid.ofRows
private theorem box27686_27_gram119_run0_eq : (box27686_27_gram118_left.bind (run row27686Orientation.signs 1 0x75a3)) = box27686_27_gram119_run0 := by decide +kernel

private theorem box27686_27_gram119_run : box27686_27_gram118_left.bind (run row27686Orientation.signs 1 0x75a3) = box27686_27_gram119_run0 :=
  box27686_27_gram119_run0_eq

private def box27686_27_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram119_run0 0 0 1 10 (163777510561230) false).map Grid.toRows)
private def box27686_27_gram119_left : Option (Grid 12) := box27686_27_gram119_leftRows.map Grid.ofRows
private theorem box27686_27_gram119_left_eq : splitChild? row27686Orientation.signs box27686_27_gram119_run0 0 0 1 10 (163777510561230) false = box27686_27_gram119_left := by decide +kernel

private def box27686_27_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram119_run0 0 0 1 10 (163777510561230) true).map Grid.toRows)
private def box27686_27_gram119_right : Option (Grid 12) := box27686_27_gram119_rightRows.map Grid.ofRows
private theorem box27686_27_gram119_right_eq : splitChild? row27686Orientation.signs box27686_27_gram119_run0 0 0 1 10 (163777510561230) true = box27686_27_gram119_right := by decide +kernel

private theorem box27686_27_gram120_run : box27686_27_gram119_left.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram119_left :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram119_left

private def box27686_27_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram119_left 0 0 1 7 (-163777510561231) false).map Grid.toRows)
private def box27686_27_gram120_left : Option (Grid 12) := box27686_27_gram120_leftRows.map Grid.ofRows
private theorem box27686_27_gram120_left_eq : splitChild? row27686Orientation.signs box27686_27_gram119_left 0 0 1 7 (-163777510561231) false = box27686_27_gram120_left := by decide +kernel

private def box27686_27_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram119_left 0 0 1 7 (-163777510561231) true).map Grid.toRows)
private def box27686_27_gram120_right : Option (Grid 12) := box27686_27_gram120_rightRows.map Grid.ofRows
private theorem box27686_27_gram120_right_eq : splitChild? row27686Orientation.signs box27686_27_gram119_left 0 0 1 7 (-163777510561231) true = box27686_27_gram120_right := by decide +kernel

private def box27686_27_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram120_left.bind (run row27686Orientation.signs 11 0x43519541a0419230321021a7a27354a1a47132717041))).map Grid.toRows)
private def box27686_27_gram121_run0 : Option (Grid 12) := box27686_27_gram121_run0Rows.map Grid.ofRows
private theorem box27686_27_gram121_run0_eq : (box27686_27_gram120_left.bind (run row27686Orientation.signs 11 0x43519541a0419230321021a7a27354a1a47132717041)) = box27686_27_gram121_run0 := by decide +kernel

private theorem box27686_27_gram121_run : box27686_27_gram120_left.bind (run row27686Orientation.signs 11 0x43519541a0419230321021a7a27354a1a47132717041) = box27686_27_gram121_run0 :=
  box27686_27_gram121_run0_eq

private def box27686_27_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram121_run0 0 0 3 7 (-50130100256815) false).map Grid.toRows)
private def box27686_27_gram121_left : Option (Grid 12) := box27686_27_gram121_leftRows.map Grid.ofRows
private theorem box27686_27_gram121_left_eq : splitChild? row27686Orientation.signs box27686_27_gram121_run0 0 0 3 7 (-50130100256815) false = box27686_27_gram121_left := by decide +kernel

private def box27686_27_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram121_run0 0 0 3 7 (-50130100256815) true).map Grid.toRows)
private def box27686_27_gram121_right : Option (Grid 12) := box27686_27_gram121_rightRows.map Grid.ofRows
private theorem box27686_27_gram121_right_eq : splitChild? row27686Orientation.signs box27686_27_gram121_run0 0 0 3 7 (-50130100256815) true = box27686_27_gram121_right := by decide +kernel

private def box27686_27_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram121_left.bind (run row27686Orientation.signs 22 0x73a88793734198709740713087a380a39073a3417341a04170314031a47097407130a0738073437170317130))).map Grid.toRows)
private def box27686_27_gram122_run0 : Option (Grid 12) := box27686_27_gram122_run0Rows.map Grid.ofRows
private theorem box27686_27_gram122_run0_eq : (box27686_27_gram121_left.bind (run row27686Orientation.signs 22 0x73a88793734198709740713087a380a39073a3417341a04170314031a47097407130a0738073437170317130)) = box27686_27_gram122_run0 := by decide +kernel

private theorem box27686_27_gram122_run : box27686_27_gram121_left.bind (run row27686Orientation.signs 22 0x73a88793734198709740713087a380a39073a3417341a04170314031a47097407130a0738073437170317130) = box27686_27_gram122_run0 :=
  box27686_27_gram122_run0_eq

def box27686_27_gram122 : Tree 12 := .close 22 0x73a88793734198709740713087a380a39073a3417341a04170314031a47097407130a0738073437170317130
private theorem box27686_27_gram122_checked : box27686_27_gram122.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram121_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram122_run (by decide +kernel)

private def box27686_27_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram121_right.bind (run row27686Orientation.signs 18 0x974071303210907370216021213032104031213032104371974071302130327170317130))).map Grid.toRows)
private def box27686_27_gram123_run0 : Option (Grid 12) := box27686_27_gram123_run0Rows.map Grid.ofRows
private theorem box27686_27_gram123_run0_eq : (box27686_27_gram121_right.bind (run row27686Orientation.signs 18 0x974071303210907370216021213032104031213032104371974071302130327170317130)) = box27686_27_gram123_run0 := by decide +kernel

private theorem box27686_27_gram123_run : box27686_27_gram121_right.bind (run row27686Orientation.signs 18 0x974071303210907370216021213032104031213032104371974071302130327170317130) = box27686_27_gram123_run0 :=
  box27686_27_gram123_run0_eq

private def box27686_27_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram123_run0 0 0 1 10 (141186272924059) false).map Grid.toRows)
private def box27686_27_gram123_left : Option (Grid 12) := box27686_27_gram123_leftRows.map Grid.ofRows
private theorem box27686_27_gram123_left_eq : splitChild? row27686Orientation.signs box27686_27_gram123_run0 0 0 1 10 (141186272924059) false = box27686_27_gram123_left := by decide +kernel

private def box27686_27_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram123_run0 0 0 1 10 (141186272924059) true).map Grid.toRows)
private def box27686_27_gram123_right : Option (Grid 12) := box27686_27_gram123_rightRows.map Grid.ofRows
private theorem box27686_27_gram123_right_eq : splitChild? row27686Orientation.signs box27686_27_gram123_run0 0 0 1 10 (141186272924059) true = box27686_27_gram123_right := by decide +kernel

private def box27686_27_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram123_left.bind (run row27686Orientation.signs 8 0x98708793987087a380a3a341a041a471))).map Grid.toRows)
private def box27686_27_gram124_run0 : Option (Grid 12) := box27686_27_gram124_run0Rows.map Grid.ofRows
private theorem box27686_27_gram124_run0_eq : (box27686_27_gram123_left.bind (run row27686Orientation.signs 8 0x98708793987087a380a3a341a041a471)) = box27686_27_gram124_run0 := by decide +kernel

private theorem box27686_27_gram124_run : box27686_27_gram123_left.bind (run row27686Orientation.signs 8 0x98708793987087a380a3a341a041a471) = box27686_27_gram124_run0 :=
  box27686_27_gram124_run0_eq

private def box27686_27_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram124_run0 0 0 3 7 (-38353278161707) false).map Grid.toRows)
private def box27686_27_gram124_left : Option (Grid 12) := box27686_27_gram124_leftRows.map Grid.ofRows
private theorem box27686_27_gram124_left_eq : splitChild? row27686Orientation.signs box27686_27_gram124_run0 0 0 3 7 (-38353278161707) false = box27686_27_gram124_left := by decide +kernel

private def box27686_27_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram124_run0 0 0 3 7 (-38353278161707) true).map Grid.toRows)
private def box27686_27_gram124_right : Option (Grid 12) := box27686_27_gram124_rightRows.map Grid.ofRows
private theorem box27686_27_gram124_right_eq : splitChild? row27686Orientation.signs box27686_27_gram124_run0 0 0 3 7 (-38353278161707) true = box27686_27_gram124_right := by decide +kernel

private def box27686_27_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram124_left.bind (run row27686Orientation.signs 4 0x73a88793a3717130))).map Grid.toRows)
private def box27686_27_gram125_run0 : Option (Grid 12) := box27686_27_gram125_run0Rows.map Grid.ofRows
private theorem box27686_27_gram125_run0_eq : (box27686_27_gram124_left.bind (run row27686Orientation.signs 4 0x73a88793a3717130)) = box27686_27_gram125_run0 := by decide +kernel

private theorem box27686_27_gram125_run : box27686_27_gram124_left.bind (run row27686Orientation.signs 4 0x73a88793a3717130) = box27686_27_gram125_run0 :=
  box27686_27_gram125_run0_eq

def box27686_27_gram125 : Tree 12 := .close 4 0x73a88793a3717130
private theorem box27686_27_gram125_checked : box27686_27_gram125.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram124_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram125_run (by decide +kernel)

private def box27686_27_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram124_right.bind (run row27686Orientation.signs 4 0x73a88793a3717130))).map Grid.toRows)
private def box27686_27_gram126_run0 : Option (Grid 12) := box27686_27_gram126_run0Rows.map Grid.ofRows
private theorem box27686_27_gram126_run0_eq : (box27686_27_gram124_right.bind (run row27686Orientation.signs 4 0x73a88793a3717130)) = box27686_27_gram126_run0 := by decide +kernel

private theorem box27686_27_gram126_run : box27686_27_gram124_right.bind (run row27686Orientation.signs 4 0x73a88793a3717130) = box27686_27_gram126_run0 :=
  box27686_27_gram126_run0_eq

def box27686_27_gram126 : Tree 12 := .close 4 0x73a88793a3717130
private theorem box27686_27_gram126_checked : box27686_27_gram126.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram124_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram126_run (by decide +kernel)

def box27686_27_gram124 : Tree 12 := .split 8 0x98708793987087a380a3a341a041a471 3 7 (-38353278161707) box27686_27_gram125 box27686_27_gram126
private theorem box27686_27_gram124_checked : box27686_27_gram124.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram123_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram124_run box27686_27_gram124_left_eq box27686_27_gram124_right_eq box27686_27_gram125_checked box27686_27_gram126_checked

private def box27686_27_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram123_right.bind (run row27686Orientation.signs 19 0xb398987087a380a38071a341a4708793a0418521987087a380a375a1a4718271a351a0416320))).map Grid.toRows)
private def box27686_27_gram127_run0 : Option (Grid 12) := box27686_27_gram127_run0Rows.map Grid.ofRows
private theorem box27686_27_gram127_run0_eq : (box27686_27_gram123_right.bind (run row27686Orientation.signs 19 0xb398987087a380a38071a341a4708793a0418521987087a380a375a1a4718271a351a0416320)) = box27686_27_gram127_run0 := by decide +kernel

private theorem box27686_27_gram127_run : box27686_27_gram123_right.bind (run row27686Orientation.signs 19 0xb398987087a380a38071a341a4708793a0418521987087a380a375a1a4718271a351a0416320) = box27686_27_gram127_run0 :=
  box27686_27_gram127_run0_eq

private def box27686_27_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram127_run0 0 0 3 7 (-38353278161707) false).map Grid.toRows)
private def box27686_27_gram127_left : Option (Grid 12) := box27686_27_gram127_leftRows.map Grid.ofRows
private theorem box27686_27_gram127_left_eq : splitChild? row27686Orientation.signs box27686_27_gram127_run0 0 0 3 7 (-38353278161707) false = box27686_27_gram127_left := by decide +kernel

private def box27686_27_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram127_run0 0 0 3 7 (-38353278161707) true).map Grid.toRows)
private def box27686_27_gram127_right : Option (Grid 12) := box27686_27_gram127_rightRows.map Grid.ofRows
private theorem box27686_27_gram127_right_eq : splitChild? row27686Orientation.signs box27686_27_gram127_run0 0 0 3 7 (-38353278161707) true = box27686_27_gram127_right := by decide +kernel

private def box27686_27_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram127_left.bind (run row27686Orientation.signs 32 0xb2959283957392738273527395b2b59275a1b2815371827152713271753197407130213073a895b6b584b18487a3879384939873b5739573857392738173b792b492b19275a1b2815471a37143718271427132717031b721974081307130962073a885a4b18487a387938493b1939273917390738073a4715471a3714371754170317130))).map Grid.toRows)
private def box27686_27_gram128_run0 : Option (Grid 12) := box27686_27_gram128_run0Rows.map Grid.ofRows
private theorem box27686_27_gram128_run0_eq : (box27686_27_gram127_left.bind (run row27686Orientation.signs 32 0xb2959283957392738273527395b2b59275a1b2815371827152713271753197407130213073a895b6b584b18487a3879384939873b5739573857392738173b792b492b19275a1b2815471a37143718271427132717031b721974081307130962073a885a4b18487a387938493b1939273917390738073a4715471a3714371754170317130)) = box27686_27_gram128_run0 := by decide +kernel

private def box27686_27_gram128_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram128_run0.bind (run row27686Orientation.signs 32 0xb2959283957392738273527395b2b59275a1b2815371827152713271753197407130213073a895b6b584b18487a3879384939873b5739573857392738173b792b492b192))).map Grid.toRows)
private def box27686_27_gram128_run32 : Option (Grid 12) := box27686_27_gram128_run32Rows.map Grid.ofRows
private theorem box27686_27_gram128_run32_eq : (box27686_27_gram128_run0.bind (run row27686Orientation.signs 32 0xb2959283957392738273527395b2b59275a1b2815371827152713271753197407130213073a895b6b584b18487a3879384939873b5739573857392738173b792b492b192)) = box27686_27_gram128_run32 := by decide +kernel

private def box27686_27_gram128_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram128_run32.bind (run row27686Orientation.signs 2 0xb2959283))).map Grid.toRows)
private def box27686_27_gram128_run64 : Option (Grid 12) := box27686_27_gram128_run64Rows.map Grid.ofRows
private theorem box27686_27_gram128_run64_eq : (box27686_27_gram128_run32.bind (run row27686Orientation.signs 2 0xb2959283)) = box27686_27_gram128_run64 := by decide +kernel

private theorem box27686_27_gram128_run : box27686_27_gram127_left.bind (run row27686Orientation.signs 66 0xb2959283957392738273527395b2b59275a1b2815371827152713271753197407130213073a895b6b584b18487a3879384939873b5739573857392738173b792b492b19275a1b2815471a37143718271427132717031b721974081307130962073a885a4b18487a387938493b1939273917390738073a4715471a3714371754170317130) = box27686_27_gram128_run64 :=
  run_from_eq row27686Orientation.signs 32 34 0xb2959283957392738273527395b2b59275a1b2815371827152713271753197407130213073a895b6b584b18487a3879384939873b5739573857392738173b792b492b19275a1b2815471a37143718271427132717031b721974081307130962073a885a4b18487a387938493b1939273917390738073a4715471a3714371754170317130 box27686_27_gram128_run0_eq (run_from_eq row27686Orientation.signs 32 2 0xb2959283957392738273527395b2b59275a1b2815371827152713271753197407130213073a895b6b584b18487a3879384939873b5739573857392738173b792b492b192 box27686_27_gram128_run32_eq (box27686_27_gram128_run64_eq))

def box27686_27_gram128 : Tree 12 := .close 66 0xb2959283957392738273527395b2b59275a1b2815371827152713271753197407130213073a895b6b584b18487a3879384939873b5739573857392738173b792b492b19275a1b2815471a37143718271427132717031b721974081307130962073a885a4b18487a387938493b1939273917390738073a4715471a3714371754170317130
private theorem box27686_27_gram128_checked : box27686_27_gram128.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram127_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram128_run (by decide +kernel)

private def box27686_27_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram127_right.bind (run row27686Orientation.signs 32 0x52b9b2a8ba8595738573a2739273b592b53275a1b28195715371827152317321974071302130b39885a7b16587a38793b193819398739573927352739173613275a1a37153713271753170317130))).map Grid.toRows)
private def box27686_27_gram129_run0 : Option (Grid 12) := box27686_27_gram129_run0Rows.map Grid.ofRows
private theorem box27686_27_gram129_run0_eq : (box27686_27_gram127_right.bind (run row27686Orientation.signs 32 0x52b9b2a8ba8595738573a2739273b592b53275a1b28195715371827152317321974071302130b39885a7b16587a38793b193819398739573927352739173613275a1a37153713271753170317130)) = box27686_27_gram129_run0 := by decide +kernel

private def box27686_27_gram129_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram129_run0.bind (run row27686Orientation.signs 7 0x52b9b2a8ba8595738573a2739273))).map Grid.toRows)
private def box27686_27_gram129_run32 : Option (Grid 12) := box27686_27_gram129_run32Rows.map Grid.ofRows
private theorem box27686_27_gram129_run32_eq : (box27686_27_gram129_run0.bind (run row27686Orientation.signs 7 0x52b9b2a8ba8595738573a2739273)) = box27686_27_gram129_run32 := by decide +kernel

private theorem box27686_27_gram129_run : box27686_27_gram127_right.bind (run row27686Orientation.signs 39 0x52b9b2a8ba8595738573a2739273b592b53275a1b28195715371827152317321974071302130b39885a7b16587a38793b193819398739573927352739173613275a1a37153713271753170317130) = box27686_27_gram129_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x52b9b2a8ba8595738573a2739273b592b53275a1b28195715371827152317321974071302130b39885a7b16587a38793b193819398739573927352739173613275a1a37153713271753170317130 box27686_27_gram129_run0_eq (box27686_27_gram129_run32_eq)

def box27686_27_gram129 : Tree 12 := .close 39 0x52b9b2a8ba8595738573a2739273b592b53275a1b28195715371827152317321974071302130b39885a7b16587a38793b193819398739573927352739173613275a1a37153713271753170317130
private theorem box27686_27_gram129_checked : box27686_27_gram129.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram127_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram129_run (by decide +kernel)

def box27686_27_gram127 : Tree 12 := .split 19 0xb398987087a380a38071a341a4708793a0418521987087a380a375a1a4718271a351a0416320 3 7 (-38353278161707) box27686_27_gram128 box27686_27_gram129
private theorem box27686_27_gram127_checked : box27686_27_gram127.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram123_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram127_run box27686_27_gram127_left_eq box27686_27_gram127_right_eq box27686_27_gram128_checked box27686_27_gram129_checked

def box27686_27_gram123 : Tree 12 := .split 18 0x974071303210907370216021213032104031213032104371974071302130327170317130 1 10 (141186272924059) box27686_27_gram124 box27686_27_gram127
private theorem box27686_27_gram123_checked : box27686_27_gram123.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram121_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram123_run box27686_27_gram123_left_eq box27686_27_gram123_right_eq box27686_27_gram124_checked box27686_27_gram127_checked

def box27686_27_gram121 : Tree 12 := .split 11 0x43519541a0419230321021a7a27354a1a47132717041 3 7 (-50130100256815) box27686_27_gram122 box27686_27_gram123
private theorem box27686_27_gram121_checked : box27686_27_gram121.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram120_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram121_run box27686_27_gram121_left_eq box27686_27_gram121_right_eq box27686_27_gram122_checked box27686_27_gram123_checked

private def box27686_27_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram120_right.bind (run row27686Orientation.signs 3 0x75a154a1a471))).map Grid.toRows)
private def box27686_27_gram130_run0 : Option (Grid 12) := box27686_27_gram130_run0Rows.map Grid.ofRows
private theorem box27686_27_gram130_run0_eq : (box27686_27_gram120_right.bind (run row27686Orientation.signs 3 0x75a154a1a471)) = box27686_27_gram130_run0 := by decide +kernel

private theorem box27686_27_gram130_run : box27686_27_gram120_right.bind (run row27686Orientation.signs 3 0x75a154a1a471) = box27686_27_gram130_run0 :=
  box27686_27_gram130_run0_eq

private def box27686_27_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram130_run0 0 0 3 7 (-50130100256815) false).map Grid.toRows)
private def box27686_27_gram130_left : Option (Grid 12) := box27686_27_gram130_leftRows.map Grid.ofRows
private theorem box27686_27_gram130_left_eq : splitChild? row27686Orientation.signs box27686_27_gram130_run0 0 0 3 7 (-50130100256815) false = box27686_27_gram130_left := by decide +kernel

private def box27686_27_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram130_run0 0 0 3 7 (-50130100256815) true).map Grid.toRows)
private def box27686_27_gram130_right : Option (Grid 12) := box27686_27_gram130_rightRows.map Grid.ofRows
private theorem box27686_27_gram130_right_eq : splitChild? row27686Orientation.signs box27686_27_gram130_run0 0 0 3 7 (-50130100256815) true = box27686_27_gram130_right := by decide +kernel

private def box27686_27_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram130_left.bind (run row27686Orientation.signs 7 0x41737341714343717341437575a3))).map Grid.toRows)
private def box27686_27_gram131_run0 : Option (Grid 12) := box27686_27_gram131_run0Rows.map Grid.ofRows
private theorem box27686_27_gram131_run0_eq : (box27686_27_gram130_left.bind (run row27686Orientation.signs 7 0x41737341714343717341437575a3)) = box27686_27_gram131_run0 := by decide +kernel

private theorem box27686_27_gram131_run : box27686_27_gram130_left.bind (run row27686Orientation.signs 7 0x41737341714343717341437575a3) = box27686_27_gram131_run0 :=
  box27686_27_gram131_run0_eq

def box27686_27_gram131 : Tree 12 := .close 7 0x41737341714343717341437575a3
private theorem box27686_27_gram131_checked : box27686_27_gram131.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram130_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram131_run (by decide +kernel)

private def box27686_27_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram130_right.bind (run row27686Orientation.signs 1 0x4375))).map Grid.toRows)
private def box27686_27_gram132_run0 : Option (Grid 12) := box27686_27_gram132_run0Rows.map Grid.ofRows
private theorem box27686_27_gram132_run0_eq : (box27686_27_gram130_right.bind (run row27686Orientation.signs 1 0x4375)) = box27686_27_gram132_run0 := by decide +kernel

private theorem box27686_27_gram132_run : box27686_27_gram130_right.bind (run row27686Orientation.signs 1 0x4375) = box27686_27_gram132_run0 :=
  box27686_27_gram132_run0_eq

private def box27686_27_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram132_run0 0 0 1 7 (-141186272924060) false).map Grid.toRows)
private def box27686_27_gram132_left : Option (Grid 12) := box27686_27_gram132_leftRows.map Grid.ofRows
private theorem box27686_27_gram132_left_eq : splitChild? row27686Orientation.signs box27686_27_gram132_run0 0 0 1 7 (-141186272924060) false = box27686_27_gram132_left := by decide +kernel

private def box27686_27_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram132_run0 0 0 1 7 (-141186272924060) true).map Grid.toRows)
private def box27686_27_gram132_right : Option (Grid 12) := box27686_27_gram132_rightRows.map Grid.ofRows
private theorem box27686_27_gram132_right_eq : splitChild? row27686Orientation.signs box27686_27_gram132_run0 0 0 1 7 (-141186272924060) true = box27686_27_gram132_right := by decide +kernel

private def box27686_27_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram132_left.bind (run row27686Orientation.signs 7 0x40319740a974a471437197417031))).map Grid.toRows)
private def box27686_27_gram133_run0 : Option (Grid 12) := box27686_27_gram133_run0Rows.map Grid.ofRows
private theorem box27686_27_gram133_run0_eq : (box27686_27_gram132_left.bind (run row27686Orientation.signs 7 0x40319740a974a471437197417031)) = box27686_27_gram133_run0 := by decide +kernel

private theorem box27686_27_gram133_run : box27686_27_gram132_left.bind (run row27686Orientation.signs 7 0x40319740a974a471437197417031) = box27686_27_gram133_run0 :=
  box27686_27_gram133_run0_eq

private def box27686_27_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram133_run0 0 0 1 10 (141186272924059) false).map Grid.toRows)
private def box27686_27_gram133_left : Option (Grid 12) := box27686_27_gram133_leftRows.map Grid.ofRows
private theorem box27686_27_gram133_left_eq : splitChild? row27686Orientation.signs box27686_27_gram133_run0 0 0 1 10 (141186272924059) false = box27686_27_gram133_left := by decide +kernel

private def box27686_27_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram133_run0 0 0 1 10 (141186272924059) true).map Grid.toRows)
private def box27686_27_gram133_right : Option (Grid 12) := box27686_27_gram133_rightRows.map Grid.ofRows
private theorem box27686_27_gram133_right_eq : splitChild? row27686Orientation.signs box27686_27_gram133_run0 0 0 1 10 (141186272924059) true = box27686_27_gram133_right := by decide +kernel

private def box27686_27_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram133_left.bind (run row27686Orientation.signs 2 0xa041a471))).map Grid.toRows)
private def box27686_27_gram134_run0 : Option (Grid 12) := box27686_27_gram134_run0Rows.map Grid.ofRows
private theorem box27686_27_gram134_run0_eq : (box27686_27_gram133_left.bind (run row27686Orientation.signs 2 0xa041a471)) = box27686_27_gram134_run0 := by decide +kernel

private theorem box27686_27_gram134_run : box27686_27_gram133_left.bind (run row27686Orientation.signs 2 0xa041a471) = box27686_27_gram134_run0 :=
  box27686_27_gram134_run0_eq

private def box27686_27_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram134_run0 0 0 3 7 (-38353278161707) false).map Grid.toRows)
private def box27686_27_gram134_left : Option (Grid 12) := box27686_27_gram134_leftRows.map Grid.ofRows
private theorem box27686_27_gram134_left_eq : splitChild? row27686Orientation.signs box27686_27_gram134_run0 0 0 3 7 (-38353278161707) false = box27686_27_gram134_left := by decide +kernel

private def box27686_27_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram134_run0 0 0 3 7 (-38353278161707) true).map Grid.toRows)
private def box27686_27_gram134_right : Option (Grid 12) := box27686_27_gram134_rightRows.map Grid.ofRows
private theorem box27686_27_gram134_right_eq : splitChild? row27686Orientation.signs box27686_27_gram134_run0 0 0 3 7 (-38353278161707) true = box27686_27_gram134_right := by decide +kernel

private def box27686_27_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram134_left.bind (run row27686Orientation.signs 17 0x98708793809198709740914087a380a390738091a341a04140319740917343717031))).map Grid.toRows)
private def box27686_27_gram135_run0 : Option (Grid 12) := box27686_27_gram135_run0Rows.map Grid.ofRows
private theorem box27686_27_gram135_run0_eq : (box27686_27_gram134_left.bind (run row27686Orientation.signs 17 0x98708793809198709740914087a380a390738091a341a04140319740917343717031)) = box27686_27_gram135_run0 := by decide +kernel

private theorem box27686_27_gram135_run : box27686_27_gram134_left.bind (run row27686Orientation.signs 17 0x98708793809198709740914087a380a390738091a341a04140319740917343717031) = box27686_27_gram135_run0 :=
  box27686_27_gram135_run0_eq

private def box27686_27_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram135_run0 0 0 1 7 (-152481891742646) false).map Grid.toRows)
private def box27686_27_gram135_left : Option (Grid 12) := box27686_27_gram135_leftRows.map Grid.ofRows
private theorem box27686_27_gram135_left_eq : splitChild? row27686Orientation.signs box27686_27_gram135_run0 0 0 1 7 (-152481891742646) false = box27686_27_gram135_left := by decide +kernel

private def box27686_27_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram135_run0 0 0 1 7 (-152481891742646) true).map Grid.toRows)
private def box27686_27_gram135_right : Option (Grid 12) := box27686_27_gram135_rightRows.map Grid.ofRows
private theorem box27686_27_gram135_right_eq : splitChild? row27686Orientation.signs box27686_27_gram135_run0 0 0 1 7 (-152481891742646) true = box27686_27_gram135_right := by decide +kernel

private def box27686_27_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram135_left.bind (run row27686Orientation.signs 4 0x73a88793a3717341))).map Grid.toRows)
private def box27686_27_gram136_run0 : Option (Grid 12) := box27686_27_gram136_run0Rows.map Grid.ofRows
private theorem box27686_27_gram136_run0_eq : (box27686_27_gram135_left.bind (run row27686Orientation.signs 4 0x73a88793a3717341)) = box27686_27_gram136_run0 := by decide +kernel

private theorem box27686_27_gram136_run : box27686_27_gram135_left.bind (run row27686Orientation.signs 4 0x73a88793a3717341) = box27686_27_gram136_run0 :=
  box27686_27_gram136_run0_eq

def box27686_27_gram136 : Tree 12 := .close 4 0x73a88793a3717341
private theorem box27686_27_gram136_checked : box27686_27_gram136.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram135_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram136_run (by decide +kernel)

private def box27686_27_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram135_right.bind (run row27686Orientation.signs 3 0x73a8a3717341))).map Grid.toRows)
private def box27686_27_gram137_run0 : Option (Grid 12) := box27686_27_gram137_run0Rows.map Grid.ofRows
private theorem box27686_27_gram137_run0_eq : (box27686_27_gram135_right.bind (run row27686Orientation.signs 3 0x73a8a3717341)) = box27686_27_gram137_run0 := by decide +kernel

private theorem box27686_27_gram137_run : box27686_27_gram135_right.bind (run row27686Orientation.signs 3 0x73a8a3717341) = box27686_27_gram137_run0 :=
  box27686_27_gram137_run0_eq

def box27686_27_gram137 : Tree 12 := .close 3 0x73a8a3717341
private theorem box27686_27_gram137_checked : box27686_27_gram137.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram135_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram137_run (by decide +kernel)

def box27686_27_gram135 : Tree 12 := .split 17 0x98708793809198709740914087a380a390738091a341a04140319740917343717031 1 7 (-152481891742646) box27686_27_gram136 box27686_27_gram137
private theorem box27686_27_gram135_checked : box27686_27_gram135.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram134_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram135_run box27686_27_gram135_left_eq box27686_27_gram135_right_eq box27686_27_gram136_checked box27686_27_gram137_checked

private theorem box27686_27_gram138_run : box27686_27_gram134_right.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram134_right :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram134_right

private def box27686_27_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram134_right 0 0 1 7 (-152481891742646) false).map Grid.toRows)
private def box27686_27_gram138_left : Option (Grid 12) := box27686_27_gram138_leftRows.map Grid.ofRows
private theorem box27686_27_gram138_left_eq : splitChild? row27686Orientation.signs box27686_27_gram134_right 0 0 1 7 (-152481891742646) false = box27686_27_gram138_left := by decide +kernel

private def box27686_27_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram134_right 0 0 1 7 (-152481891742646) true).map Grid.toRows)
private def box27686_27_gram138_right : Option (Grid 12) := box27686_27_gram138_rightRows.map Grid.ofRows
private theorem box27686_27_gram138_right_eq : splitChild? row27686Orientation.signs box27686_27_gram134_right 0 0 1 7 (-152481891742646) true = box27686_27_gram138_right := by decide +kernel

private def box27686_27_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram138_left.bind (run row27686Orientation.signs 8 0x73a887939870974087a380a3a3717031))).map Grid.toRows)
private def box27686_27_gram139_run0 : Option (Grid 12) := box27686_27_gram139_run0Rows.map Grid.ofRows
private theorem box27686_27_gram139_run0_eq : (box27686_27_gram138_left.bind (run row27686Orientation.signs 8 0x73a887939870974087a380a3a3717031)) = box27686_27_gram139_run0 := by decide +kernel

private theorem box27686_27_gram139_run : box27686_27_gram138_left.bind (run row27686Orientation.signs 8 0x73a887939870974087a380a3a3717031) = box27686_27_gram139_run0 :=
  box27686_27_gram139_run0_eq

def box27686_27_gram139 : Tree 12 := .close 8 0x73a887939870974087a380a3a3717031
private theorem box27686_27_gram139_checked : box27686_27_gram139.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram138_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram139_run (by decide +kernel)

private def box27686_27_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram138_right.bind (run row27686Orientation.signs 9 0x73a887939870974087a380a39073a3717031))).map Grid.toRows)
private def box27686_27_gram140_run0 : Option (Grid 12) := box27686_27_gram140_run0Rows.map Grid.ofRows
private theorem box27686_27_gram140_run0_eq : (box27686_27_gram138_right.bind (run row27686Orientation.signs 9 0x73a887939870974087a380a39073a3717031)) = box27686_27_gram140_run0 := by decide +kernel

private theorem box27686_27_gram140_run : box27686_27_gram138_right.bind (run row27686Orientation.signs 9 0x73a887939870974087a380a39073a3717031) = box27686_27_gram140_run0 :=
  box27686_27_gram140_run0_eq

def box27686_27_gram140 : Tree 12 := .close 9 0x73a887939870974087a380a39073a3717031
private theorem box27686_27_gram140_checked : box27686_27_gram140.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram138_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram140_run (by decide +kernel)

def box27686_27_gram138 : Tree 12 := .split 0 0x0 1 7 (-152481891742646) box27686_27_gram139 box27686_27_gram140
private theorem box27686_27_gram138_checked : box27686_27_gram138.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram134_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram138_run box27686_27_gram138_left_eq box27686_27_gram138_right_eq box27686_27_gram139_checked box27686_27_gram140_checked

def box27686_27_gram134 : Tree 12 := .split 2 0xa041a471 3 7 (-38353278161707) box27686_27_gram135 box27686_27_gram138
private theorem box27686_27_gram134_checked : box27686_27_gram134.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram133_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram134_run box27686_27_gram134_left_eq box27686_27_gram134_right_eq box27686_27_gram135_checked box27686_27_gram138_checked

private def box27686_27_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram133_right.bind (run row27686Orientation.signs 7 0xa94080a3a051a341a0415041a471))).map Grid.toRows)
private def box27686_27_gram141_run0 : Option (Grid 12) := box27686_27_gram141_run0Rows.map Grid.ofRows
private theorem box27686_27_gram141_run0_eq : (box27686_27_gram133_right.bind (run row27686Orientation.signs 7 0xa94080a3a051a341a0415041a471)) = box27686_27_gram141_run0 := by decide +kernel

private theorem box27686_27_gram141_run : box27686_27_gram133_right.bind (run row27686Orientation.signs 7 0xa94080a3a051a341a0415041a471) = box27686_27_gram141_run0 :=
  box27686_27_gram141_run0_eq

private def box27686_27_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram141_run0 0 0 3 7 (-38353278161707) false).map Grid.toRows)
private def box27686_27_gram141_left : Option (Grid 12) := box27686_27_gram141_leftRows.map Grid.ofRows
private theorem box27686_27_gram141_left_eq : splitChild? row27686Orientation.signs box27686_27_gram141_run0 0 0 3 7 (-38353278161707) false = box27686_27_gram141_left := by decide +kernel

private def box27686_27_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram141_run0 0 0 3 7 (-38353278161707) true).map Grid.toRows)
private def box27686_27_gram141_right : Option (Grid 12) := box27686_27_gram141_rightRows.map Grid.ofRows
private theorem box27686_27_gram141_right_eq : splitChild? row27686Orientation.signs box27686_27_gram141_run0 0 0 3 7 (-38353278161707) true = box27686_27_gram141_right := by decide +kernel

private def box27686_27_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram141_left.bind (run row27686Orientation.signs 12 0x9870809198708793917390739870974087a39073a3717031))).map Grid.toRows)
private def box27686_27_gram142_run0 : Option (Grid 12) := box27686_27_gram142_run0Rows.map Grid.ofRows
private theorem box27686_27_gram142_run0_eq : (box27686_27_gram141_left.bind (run row27686Orientation.signs 12 0x9870809198708793917390739870974087a39073a3717031)) = box27686_27_gram142_run0 := by decide +kernel

private theorem box27686_27_gram142_run : box27686_27_gram141_left.bind (run row27686Orientation.signs 12 0x9870809198708793917390739870974087a39073a3717031) = box27686_27_gram142_run0 :=
  box27686_27_gram142_run0_eq

private def box27686_27_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram142_run0 0 0 1 7 (-152481891742646) false).map Grid.toRows)
private def box27686_27_gram142_left : Option (Grid 12) := box27686_27_gram142_leftRows.map Grid.ofRows
private theorem box27686_27_gram142_left_eq : splitChild? row27686Orientation.signs box27686_27_gram142_run0 0 0 1 7 (-152481891742646) false = box27686_27_gram142_left := by decide +kernel

private def box27686_27_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram142_run0 0 0 1 7 (-152481891742646) true).map Grid.toRows)
private def box27686_27_gram142_right : Option (Grid 12) := box27686_27_gram142_rightRows.map Grid.ofRows
private theorem box27686_27_gram142_right_eq : splitChild? row27686Orientation.signs box27686_27_gram142_run0 0 0 1 7 (-152481891742646) true = box27686_27_gram142_right := by decide +kernel

private def box27686_27_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram142_left.bind (run row27686Orientation.signs 15 0xa9b8a973ba81b198a3878793b19398739740b39887a39873a37173417031))).map Grid.toRows)
private def box27686_27_gram143_run0 : Option (Grid 12) := box27686_27_gram143_run0Rows.map Grid.ofRows
private theorem box27686_27_gram143_run0_eq : (box27686_27_gram142_left.bind (run row27686Orientation.signs 15 0xa9b8a973ba81b198a3878793b19398739740b39887a39873a37173417031)) = box27686_27_gram143_run0 := by decide +kernel

private theorem box27686_27_gram143_run : box27686_27_gram142_left.bind (run row27686Orientation.signs 15 0xa9b8a973ba81b198a3878793b19398739740b39887a39873a37173417031) = box27686_27_gram143_run0 :=
  box27686_27_gram143_run0_eq

def box27686_27_gram143 : Tree 12 := .close 15 0xa9b8a973ba81b198a3878793b19398739740b39887a39873a37173417031
private theorem box27686_27_gram143_checked : box27686_27_gram143.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram142_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram143_run (by decide +kernel)

private def box27686_27_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram142_right.bind (run row27686Orientation.signs 27 0xb783b753b571b3a9a9b8b7a8b198ba83b783b183a9739873b3a9b398a387b18487a387938493a983a9739873974375a1a37143717341))).map Grid.toRows)
private def box27686_27_gram144_run0 : Option (Grid 12) := box27686_27_gram144_run0Rows.map Grid.ofRows
private theorem box27686_27_gram144_run0_eq : (box27686_27_gram142_right.bind (run row27686Orientation.signs 27 0xb783b753b571b3a9a9b8b7a8b198ba83b783b183a9739873b3a9b398a387b18487a387938493a983a9739873974375a1a37143717341)) = box27686_27_gram144_run0 := by decide +kernel

private theorem box27686_27_gram144_run : box27686_27_gram142_right.bind (run row27686Orientation.signs 27 0xb783b753b571b3a9a9b8b7a8b198ba83b783b183a9739873b3a9b398a387b18487a387938493a983a9739873974375a1a37143717341) = box27686_27_gram144_run0 :=
  box27686_27_gram144_run0_eq

def box27686_27_gram144 : Tree 12 := .close 27 0xb783b753b571b3a9a9b8b7a8b198ba83b783b183a9739873b3a9b398a387b18487a387938493a983a9739873974375a1a37143717341
private theorem box27686_27_gram144_checked : box27686_27_gram144.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram142_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram144_run (by decide +kernel)

def box27686_27_gram142 : Tree 12 := .split 12 0x9870809198708793917390739870974087a39073a3717031 1 7 (-152481891742646) box27686_27_gram143 box27686_27_gram144
private theorem box27686_27_gram142_checked : box27686_27_gram142.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram141_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram142_run box27686_27_gram142_left_eq box27686_27_gram142_right_eq box27686_27_gram143_checked box27686_27_gram144_checked

private def box27686_27_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram141_right.bind (run row27686Orientation.signs 11 0xb398987398708073879390739870974087a390737031))).map Grid.toRows)
private def box27686_27_gram145_run0 : Option (Grid 12) := box27686_27_gram145_run0Rows.map Grid.ofRows
private theorem box27686_27_gram145_run0_eq : (box27686_27_gram141_right.bind (run row27686Orientation.signs 11 0xb398987398708073879390739870974087a390737031)) = box27686_27_gram145_run0 := by decide +kernel

private theorem box27686_27_gram145_run : box27686_27_gram141_right.bind (run row27686Orientation.signs 11 0xb398987398708073879390739870974087a390737031) = box27686_27_gram145_run0 :=
  box27686_27_gram145_run0_eq

private def box27686_27_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram145_run0 0 0 1 7 (-152481891742646) false).map Grid.toRows)
private def box27686_27_gram145_left : Option (Grid 12) := box27686_27_gram145_leftRows.map Grid.ofRows
private theorem box27686_27_gram145_left_eq : splitChild? row27686Orientation.signs box27686_27_gram145_run0 0 0 1 7 (-152481891742646) false = box27686_27_gram145_left := by decide +kernel

private def box27686_27_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram145_run0 0 0 1 7 (-152481891742646) true).map Grid.toRows)
private def box27686_27_gram145_right : Option (Grid 12) := box27686_27_gram145_rightRows.map Grid.ofRows
private theorem box27686_27_gram145_right_eq : splitChild? row27686Orientation.signs box27686_27_gram145_run0 0 0 1 7 (-152481891742646) true = box27686_27_gram145_right := by decide +kernel

private def box27686_27_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram145_left.bind (run row27686Orientation.signs 16 0x40a9a9b89873ba81a9409740b198b193987391738173a04187a3a471a3717031))).map Grid.toRows)
private def box27686_27_gram146_run0 : Option (Grid 12) := box27686_27_gram146_run0Rows.map Grid.ofRows
private theorem box27686_27_gram146_run0_eq : (box27686_27_gram145_left.bind (run row27686Orientation.signs 16 0x40a9a9b89873ba81a9409740b198b193987391738173a04187a3a471a3717031)) = box27686_27_gram146_run0 := by decide +kernel

private theorem box27686_27_gram146_run : box27686_27_gram145_left.bind (run row27686Orientation.signs 16 0x40a9a9b89873ba81a9409740b198b193987391738173a04187a3a471a3717031) = box27686_27_gram146_run0 :=
  box27686_27_gram146_run0_eq

def box27686_27_gram146 : Tree 12 := .close 16 0x40a9a9b89873ba81a9409740b198b193987391738173a04187a3a471a3717031
private theorem box27686_27_gram146_checked : box27686_27_gram146.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram145_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram146_run (by decide +kernel)

private def box27686_27_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram145_right.bind (run row27686Orientation.signs 13 0x73a9a9b8a973ba819740b198b19398739173817387a3a3717031))).map Grid.toRows)
private def box27686_27_gram147_run0 : Option (Grid 12) := box27686_27_gram147_run0Rows.map Grid.ofRows
private theorem box27686_27_gram147_run0_eq : (box27686_27_gram145_right.bind (run row27686Orientation.signs 13 0x73a9a9b8a973ba819740b198b19398739173817387a3a3717031)) = box27686_27_gram147_run0 := by decide +kernel

private theorem box27686_27_gram147_run : box27686_27_gram145_right.bind (run row27686Orientation.signs 13 0x73a9a9b8a973ba819740b198b19398739173817387a3a3717031) = box27686_27_gram147_run0 :=
  box27686_27_gram147_run0_eq

def box27686_27_gram147 : Tree 12 := .close 13 0x73a9a9b8a973ba819740b198b19398739173817387a3a3717031
private theorem box27686_27_gram147_checked : box27686_27_gram147.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram145_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram147_run (by decide +kernel)

def box27686_27_gram145 : Tree 12 := .split 11 0xb398987398708073879390739870974087a390737031 1 7 (-152481891742646) box27686_27_gram146 box27686_27_gram147
private theorem box27686_27_gram145_checked : box27686_27_gram145.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram141_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram145_run box27686_27_gram145_left_eq box27686_27_gram145_right_eq box27686_27_gram146_checked box27686_27_gram147_checked

def box27686_27_gram141 : Tree 12 := .split 7 0xa94080a3a051a341a0415041a471 3 7 (-38353278161707) box27686_27_gram142 box27686_27_gram145
private theorem box27686_27_gram141_checked : box27686_27_gram141.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram133_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram141_run box27686_27_gram141_left_eq box27686_27_gram141_right_eq box27686_27_gram142_checked box27686_27_gram145_checked

def box27686_27_gram133 : Tree 12 := .split 7 0x40319740a974a471437197417031 1 10 (141186272924059) box27686_27_gram134 box27686_27_gram141
private theorem box27686_27_gram133_checked : box27686_27_gram133.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram132_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram133_run box27686_27_gram133_left_eq box27686_27_gram133_right_eq box27686_27_gram134_checked box27686_27_gram141_checked

private def box27686_27_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram132_right.bind (run row27686Orientation.signs 6 0x97417341a931403191434371))).map Grid.toRows)
private def box27686_27_gram148_run0 : Option (Grid 12) := box27686_27_gram148_run0Rows.map Grid.ofRows
private theorem box27686_27_gram148_run0_eq : (box27686_27_gram132_right.bind (run row27686Orientation.signs 6 0x97417341a931403191434371)) = box27686_27_gram148_run0 := by decide +kernel

private theorem box27686_27_gram148_run : box27686_27_gram132_right.bind (run row27686Orientation.signs 6 0x97417341a931403191434371) = box27686_27_gram148_run0 :=
  box27686_27_gram148_run0_eq

private def box27686_27_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram148_run0 0 0 1 10 (141186272924059) false).map Grid.toRows)
private def box27686_27_gram148_left : Option (Grid 12) := box27686_27_gram148_leftRows.map Grid.ofRows
private theorem box27686_27_gram148_left_eq : splitChild? row27686Orientation.signs box27686_27_gram148_run0 0 0 1 10 (141186272924059) false = box27686_27_gram148_left := by decide +kernel

private def box27686_27_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram148_run0 0 0 1 10 (141186272924059) true).map Grid.toRows)
private def box27686_27_gram148_right : Option (Grid 12) := box27686_27_gram148_rightRows.map Grid.ofRows
private theorem box27686_27_gram148_right_eq : splitChild? row27686Orientation.signs box27686_27_gram148_run0 0 0 1 10 (141186272924059) true = box27686_27_gram148_right := by decide +kernel

private theorem box27686_27_gram149_run : box27686_27_gram148_left.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram148_left :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram148_left

private def box27686_27_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram148_left 0 0 1 7 (-129890654105475) false).map Grid.toRows)
private def box27686_27_gram149_left : Option (Grid 12) := box27686_27_gram149_leftRows.map Grid.ofRows
private theorem box27686_27_gram149_left_eq : splitChild? row27686Orientation.signs box27686_27_gram148_left 0 0 1 7 (-129890654105475) false = box27686_27_gram149_left := by decide +kernel

private def box27686_27_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram148_left 0 0 1 7 (-129890654105475) true).map Grid.toRows)
private def box27686_27_gram149_right : Option (Grid 12) := box27686_27_gram149_rightRows.map Grid.ofRows
private theorem box27686_27_gram149_right_eq : splitChild? row27686Orientation.signs box27686_27_gram148_left 0 0 1 7 (-129890654105475) true = box27686_27_gram149_right := by decide +kernel

private def box27686_27_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram149_left.bind (run row27686Orientation.signs 15 0x984080a3849380919871a0419740914087a39143a471a371437173417031))).map Grid.toRows)
private def box27686_27_gram150_run0 : Option (Grid 12) := box27686_27_gram150_run0Rows.map Grid.ofRows
private theorem box27686_27_gram150_run0_eq : (box27686_27_gram149_left.bind (run row27686Orientation.signs 15 0x984080a3849380919871a0419740914087a39143a471a371437173417031)) = box27686_27_gram150_run0 := by decide +kernel

private theorem box27686_27_gram150_run : box27686_27_gram149_left.bind (run row27686Orientation.signs 15 0x984080a3849380919871a0419740914087a39143a471a371437173417031) = box27686_27_gram150_run0 :=
  box27686_27_gram150_run0_eq

private def box27686_27_gram150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram150_run0 0 0 1 10 (129890654105473) false).map Grid.toRows)
private def box27686_27_gram150_left : Option (Grid 12) := box27686_27_gram150_leftRows.map Grid.ofRows
private theorem box27686_27_gram150_left_eq : splitChild? row27686Orientation.signs box27686_27_gram150_run0 0 0 1 10 (129890654105473) false = box27686_27_gram150_left := by decide +kernel

private def box27686_27_gram150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram150_run0 0 0 1 10 (129890654105473) true).map Grid.toRows)
private def box27686_27_gram150_right : Option (Grid 12) := box27686_27_gram150_rightRows.map Grid.ofRows
private theorem box27686_27_gram150_right_eq : splitChild? row27686Orientation.signs box27686_27_gram150_run0 0 0 1 10 (129890654105473) true = box27686_27_gram150_right := by decide +kernel

private def box27686_27_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram150_left.bind (run row27686Orientation.signs 7 0xa09490a3a983a083a971a471a341))).map Grid.toRows)
private def box27686_27_gram151_run0 : Option (Grid 12) := box27686_27_gram151_run0Rows.map Grid.ofRows
private theorem box27686_27_gram151_run0_eq : (box27686_27_gram150_left.bind (run row27686Orientation.signs 7 0xa09490a3a983a083a971a471a341)) = box27686_27_gram151_run0 := by decide +kernel

private theorem box27686_27_gram151_run : box27686_27_gram150_left.bind (run row27686Orientation.signs 7 0xa09490a3a983a083a971a471a341) = box27686_27_gram151_run0 :=
  box27686_27_gram151_run0_eq

def box27686_27_gram151 : Tree 12 := .close 7 0xa09490a3a983a083a971a471a341
private theorem box27686_27_gram151_checked : box27686_27_gram151.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram150_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram151_run (by decide +kernel)

private def box27686_27_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram150_right.bind (run row27686Orientation.signs 7 0x73a88793a341984080a3a471a041))).map Grid.toRows)
private def box27686_27_gram152_run0 : Option (Grid 12) := box27686_27_gram152_run0Rows.map Grid.ofRows
private theorem box27686_27_gram152_run0_eq : (box27686_27_gram150_right.bind (run row27686Orientation.signs 7 0x73a88793a341984080a3a471a041)) = box27686_27_gram152_run0 := by decide +kernel

private theorem box27686_27_gram152_run : box27686_27_gram150_right.bind (run row27686Orientation.signs 7 0x73a88793a341984080a3a471a041) = box27686_27_gram152_run0 :=
  box27686_27_gram152_run0_eq

def box27686_27_gram152 : Tree 12 := .close 7 0x73a88793a341984080a3a471a041
private theorem box27686_27_gram152_checked : box27686_27_gram152.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram150_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram152_run (by decide +kernel)

def box27686_27_gram150 : Tree 12 := .split 15 0x984080a3849380919871a0419740914087a39143a471a371437173417031 1 10 (129890654105473) box27686_27_gram151 box27686_27_gram152
private theorem box27686_27_gram150_checked : box27686_27_gram150.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram149_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram150_run box27686_27_gram150_left_eq box27686_27_gram150_right_eq box27686_27_gram151_checked box27686_27_gram152_checked

private def box27686_27_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram149_right.bind (run row27686Orientation.signs 27 0xb193b39887939873917398409740914080a3879384939043809198718471a04170314031974087a384939143a471a371437173417031))).map Grid.toRows)
private def box27686_27_gram153_run0 : Option (Grid 12) := box27686_27_gram153_run0Rows.map Grid.ofRows
private theorem box27686_27_gram153_run0_eq : (box27686_27_gram149_right.bind (run row27686Orientation.signs 27 0xb193b39887939873917398409740914080a3879384939043809198718471a04170314031974087a384939143a471a371437173417031)) = box27686_27_gram153_run0 := by decide +kernel

private theorem box27686_27_gram153_run : box27686_27_gram149_right.bind (run row27686Orientation.signs 27 0xb193b39887939873917398409740914080a3879384939043809198718471a04170314031974087a384939143a471a371437173417031) = box27686_27_gram153_run0 :=
  box27686_27_gram153_run0_eq

private def box27686_27_gram153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram153_run0 0 0 1 10 (129890654105473) false).map Grid.toRows)
private def box27686_27_gram153_left : Option (Grid 12) := box27686_27_gram153_leftRows.map Grid.ofRows
private theorem box27686_27_gram153_left_eq : splitChild? row27686Orientation.signs box27686_27_gram153_run0 0 0 1 10 (129890654105473) false = box27686_27_gram153_left := by decide +kernel

private def box27686_27_gram153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram153_run0 0 0 1 10 (129890654105473) true).map Grid.toRows)
private def box27686_27_gram153_right : Option (Grid 12) := box27686_27_gram153_rightRows.map Grid.ofRows
private theorem box27686_27_gram153_right_eq : splitChild? row27686Orientation.signs box27686_27_gram153_run0 0 0 1 10 (129890654105473) true = box27686_27_gram153_right := by decide +kernel

private def box27686_27_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram153_left.bind (run row27686Orientation.signs 2 0x73a8a341))).map Grid.toRows)
private def box27686_27_gram154_run0 : Option (Grid 12) := box27686_27_gram154_run0Rows.map Grid.ofRows
private theorem box27686_27_gram154_run0_eq : (box27686_27_gram153_left.bind (run row27686Orientation.signs 2 0x73a8a341)) = box27686_27_gram154_run0 := by decide +kernel

private theorem box27686_27_gram154_run : box27686_27_gram153_left.bind (run row27686Orientation.signs 2 0x73a8a341) = box27686_27_gram154_run0 :=
  box27686_27_gram154_run0_eq

def box27686_27_gram154 : Tree 12 := .close 2 0x73a8a341
private theorem box27686_27_gram154_checked : box27686_27_gram154.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram153_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram154_run (by decide +kernel)

private def box27686_27_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram153_right.bind (run row27686Orientation.signs 32 0xb793b7539740b3a9b7a8b375b79497a3b783b573ba81b7817031a940b3a973a8b398b198b794a983908398735371a341a041a94087a380a3a07375a1a471a371a341a041))).map Grid.toRows)
private def box27686_27_gram155_run0 : Option (Grid 12) := box27686_27_gram155_run0Rows.map Grid.ofRows
private theorem box27686_27_gram155_run0_eq : (box27686_27_gram153_right.bind (run row27686Orientation.signs 32 0xb793b7539740b3a9b7a8b375b79497a3b783b573ba81b7817031a940b3a973a8b398b198b794a983908398735371a341a041a94087a380a3a07375a1a471a371a341a041)) = box27686_27_gram155_run0 := by decide +kernel

private def box27686_27_gram155_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram155_run0.bind (run row27686Orientation.signs 2 0xb793b753))).map Grid.toRows)
private def box27686_27_gram155_run32 : Option (Grid 12) := box27686_27_gram155_run32Rows.map Grid.ofRows
private theorem box27686_27_gram155_run32_eq : (box27686_27_gram155_run0.bind (run row27686Orientation.signs 2 0xb793b753)) = box27686_27_gram155_run32 := by decide +kernel

private theorem box27686_27_gram155_run : box27686_27_gram153_right.bind (run row27686Orientation.signs 34 0xb793b7539740b3a9b7a8b375b79497a3b783b573ba81b7817031a940b3a973a8b398b198b794a983908398735371a341a041a94087a380a3a07375a1a471a371a341a041) = box27686_27_gram155_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0xb793b7539740b3a9b7a8b375b79497a3b783b573ba81b7817031a940b3a973a8b398b198b794a983908398735371a341a041a94087a380a3a07375a1a471a371a341a041 box27686_27_gram155_run0_eq (box27686_27_gram155_run32_eq)

def box27686_27_gram155 : Tree 12 := .close 34 0xb793b7539740b3a9b7a8b375b79497a3b783b573ba81b7817031a940b3a973a8b398b198b794a983908398735371a341a041a94087a380a3a07375a1a471a371a341a041
private theorem box27686_27_gram155_checked : box27686_27_gram155.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram153_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram155_run (by decide +kernel)

def box27686_27_gram153 : Tree 12 := .split 27 0xb193b39887939873917398409740914080a3879384939043809198718471a04170314031974087a384939143a471a371437173417031 1 10 (129890654105473) box27686_27_gram154 box27686_27_gram155
private theorem box27686_27_gram153_checked : box27686_27_gram153.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram149_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram153_run box27686_27_gram153_left_eq box27686_27_gram153_right_eq box27686_27_gram154_checked box27686_27_gram155_checked

def box27686_27_gram149 : Tree 12 := .split 0 0x0 1 7 (-129890654105475) box27686_27_gram150 box27686_27_gram153
private theorem box27686_27_gram149_checked : box27686_27_gram149.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram148_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram149_run box27686_27_gram149_left_eq box27686_27_gram149_right_eq box27686_27_gram150_checked box27686_27_gram153_checked

private def box27686_27_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram148_right.bind (run row27686Orientation.signs 13 0x9840849398408493981087a380a38091a341a04175a1a971a471))).map Grid.toRows)
private def box27686_27_gram156_run0 : Option (Grid 12) := box27686_27_gram156_run0Rows.map Grid.ofRows
private theorem box27686_27_gram156_run0_eq : (box27686_27_gram148_right.bind (run row27686Orientation.signs 13 0x9840849398408493981087a380a38091a341a04175a1a971a471)) = box27686_27_gram156_run0 := by decide +kernel

private theorem box27686_27_gram156_run : box27686_27_gram148_right.bind (run row27686Orientation.signs 13 0x9840849398408493981087a380a38091a341a04175a1a971a471) = box27686_27_gram156_run0 :=
  box27686_27_gram156_run0_eq

private def box27686_27_gram156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram156_run0 0 0 1 7 (-129890654105475) false).map Grid.toRows)
private def box27686_27_gram156_left : Option (Grid 12) := box27686_27_gram156_leftRows.map Grid.ofRows
private theorem box27686_27_gram156_left_eq : splitChild? row27686Orientation.signs box27686_27_gram156_run0 0 0 1 7 (-129890654105475) false = box27686_27_gram156_left := by decide +kernel

private def box27686_27_gram156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram156_run0 0 0 1 7 (-129890654105475) true).map Grid.toRows)
private def box27686_27_gram156_right : Option (Grid 12) := box27686_27_gram156_rightRows.map Grid.ofRows
private theorem box27686_27_gram156_right_eq : splitChild? row27686Orientation.signs box27686_27_gram156_run0 0 0 1 7 (-129890654105475) true = box27686_27_gram156_right := by decide +kernel

private def box27686_27_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram156_left.bind (run row27686Orientation.signs 32 0xb197b175917475b397a3b793b173b753b397a397b37597a3b783b573b3a9a9b8b7a8ba81b1988793b193a973987391739740b398987370314031a9409840974087a380a38493a07375a18471a371437173417031))).map Grid.toRows)
private def box27686_27_gram157_run0 : Option (Grid 12) := box27686_27_gram157_run0Rows.map Grid.ofRows
private theorem box27686_27_gram157_run0_eq : (box27686_27_gram156_left.bind (run row27686Orientation.signs 32 0xb197b175917475b397a3b793b173b753b397a397b37597a3b783b573b3a9a9b8b7a8ba81b1988793b193a973987391739740b398987370314031a9409840974087a380a38493a07375a18471a371437173417031)) = box27686_27_gram157_run0 := by decide +kernel

private def box27686_27_gram157_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram157_run0.bind (run row27686Orientation.signs 10 0xb197b175917475b397a3b793b173b753b397a397))).map Grid.toRows)
private def box27686_27_gram157_run32 : Option (Grid 12) := box27686_27_gram157_run32Rows.map Grid.ofRows
private theorem box27686_27_gram157_run32_eq : (box27686_27_gram157_run0.bind (run row27686Orientation.signs 10 0xb197b175917475b397a3b793b173b753b397a397)) = box27686_27_gram157_run32 := by decide +kernel

private theorem box27686_27_gram157_run : box27686_27_gram156_left.bind (run row27686Orientation.signs 42 0xb197b175917475b397a3b793b173b753b397a397b37597a3b783b573b3a9a9b8b7a8ba81b1988793b193a973987391739740b398987370314031a9409840974087a380a38493a07375a18471a371437173417031) = box27686_27_gram157_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0xb197b175917475b397a3b793b173b753b397a397b37597a3b783b573b3a9a9b8b7a8ba81b1988793b193a973987391739740b398987370314031a9409840974087a380a38493a07375a18471a371437173417031 box27686_27_gram157_run0_eq (box27686_27_gram157_run32_eq)

def box27686_27_gram157 : Tree 12 := .close 42 0xb197b175917475b397a3b793b173b753b397a397b37597a3b783b573b3a9a9b8b7a8ba81b1988793b193a973987391739740b398987370314031a9409840974087a380a38493a07375a18471a371437173417031
private theorem box27686_27_gram157_checked : box27686_27_gram157.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram156_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram157_run (by decide +kernel)

private def box27686_27_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram156_right.bind (run row27686Orientation.signs 32 0xb753b791b7a8b397b197ba93b793b1a5b37597a3b783b573b3a9a9b8b7a8ba81b781b1988793b193a9739873917397409140b39898739043703140319840974087a375a18471a3715371437173417031))).map Grid.toRows)
private def box27686_27_gram158_run0 : Option (Grid 12) := box27686_27_gram158_run0Rows.map Grid.ofRows
private theorem box27686_27_gram158_run0_eq : (box27686_27_gram156_right.bind (run row27686Orientation.signs 32 0xb753b791b7a8b397b197ba93b793b1a5b37597a3b783b573b3a9a9b8b7a8ba81b781b1988793b193a9739873917397409140b39898739043703140319840974087a375a18471a3715371437173417031)) = box27686_27_gram158_run0 := by decide +kernel

private def box27686_27_gram158_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram158_run0.bind (run row27686Orientation.signs 8 0xb753b791b7a8b397b197ba93b793b1a5))).map Grid.toRows)
private def box27686_27_gram158_run32 : Option (Grid 12) := box27686_27_gram158_run32Rows.map Grid.ofRows
private theorem box27686_27_gram158_run32_eq : (box27686_27_gram158_run0.bind (run row27686Orientation.signs 8 0xb753b791b7a8b397b197ba93b793b1a5)) = box27686_27_gram158_run32 := by decide +kernel

private theorem box27686_27_gram158_run : box27686_27_gram156_right.bind (run row27686Orientation.signs 40 0xb753b791b7a8b397b197ba93b793b1a5b37597a3b783b573b3a9a9b8b7a8ba81b781b1988793b193a9739873917397409140b39898739043703140319840974087a375a18471a3715371437173417031) = box27686_27_gram158_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0xb753b791b7a8b397b197ba93b793b1a5b37597a3b783b573b3a9a9b8b7a8ba81b781b1988793b193a9739873917397409140b39898739043703140319840974087a375a18471a3715371437173417031 box27686_27_gram158_run0_eq (box27686_27_gram158_run32_eq)

def box27686_27_gram158 : Tree 12 := .close 40 0xb753b791b7a8b397b197ba93b793b1a5b37597a3b783b573b3a9a9b8b7a8ba81b781b1988793b193a9739873917397409140b39898739043703140319840974087a375a18471a3715371437173417031
private theorem box27686_27_gram158_checked : box27686_27_gram158.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram156_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram158_run (by decide +kernel)

def box27686_27_gram156 : Tree 12 := .split 13 0x9840849398408493981087a380a38091a341a04175a1a971a471 1 7 (-129890654105475) box27686_27_gram157 box27686_27_gram158
private theorem box27686_27_gram156_checked : box27686_27_gram156.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram148_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram156_run box27686_27_gram156_left_eq box27686_27_gram156_right_eq box27686_27_gram157_checked box27686_27_gram158_checked

def box27686_27_gram148 : Tree 12 := .split 6 0x97417341a931403191434371 1 10 (141186272924059) box27686_27_gram149 box27686_27_gram156
private theorem box27686_27_gram148_checked : box27686_27_gram148.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram132_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram148_run box27686_27_gram148_left_eq box27686_27_gram148_right_eq box27686_27_gram149_checked box27686_27_gram156_checked

def box27686_27_gram132 : Tree 12 := .split 1 0x4375 1 7 (-141186272924060) box27686_27_gram133 box27686_27_gram148
private theorem box27686_27_gram132_checked : box27686_27_gram132.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram130_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram132_run box27686_27_gram132_left_eq box27686_27_gram132_right_eq box27686_27_gram133_checked box27686_27_gram148_checked

def box27686_27_gram130 : Tree 12 := .split 3 0x75a154a1a471 3 7 (-50130100256815) box27686_27_gram131 box27686_27_gram132
private theorem box27686_27_gram130_checked : box27686_27_gram130.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram120_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram130_run box27686_27_gram130_left_eq box27686_27_gram130_right_eq box27686_27_gram131_checked box27686_27_gram132_checked

def box27686_27_gram120 : Tree 12 := .split 0 0x0 1 7 (-163777510561231) box27686_27_gram121 box27686_27_gram130
private theorem box27686_27_gram120_checked : box27686_27_gram120.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram119_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram120_run box27686_27_gram120_left_eq box27686_27_gram120_right_eq box27686_27_gram121_checked box27686_27_gram130_checked

private def box27686_27_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram119_right.bind (run row27686Orientation.signs 9 0x43755471713070a3a931a03175a371a3a351))).map Grid.toRows)
private def box27686_27_gram159_run0 : Option (Grid 12) := box27686_27_gram159_run0Rows.map Grid.ofRows
private theorem box27686_27_gram159_run0_eq : (box27686_27_gram119_right.bind (run row27686Orientation.signs 9 0x43755471713070a3a931a03175a371a3a351)) = box27686_27_gram159_run0 := by decide +kernel

private theorem box27686_27_gram159_run : box27686_27_gram119_right.bind (run row27686Orientation.signs 9 0x43755471713070a3a931a03175a371a3a351) = box27686_27_gram159_run0 :=
  box27686_27_gram159_run0_eq

private def box27686_27_gram159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram159_run0 0 0 1 7 (-171489191491345) false).map Grid.toRows)
private def box27686_27_gram159_left : Option (Grid 12) := box27686_27_gram159_leftRows.map Grid.ofRows
private theorem box27686_27_gram159_left_eq : splitChild? row27686Orientation.signs box27686_27_gram159_run0 0 0 1 7 (-171489191491345) false = box27686_27_gram159_left := by decide +kernel

private def box27686_27_gram159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram159_run0 0 0 1 7 (-171489191491345) true).map Grid.toRows)
private def box27686_27_gram159_right : Option (Grid 12) := box27686_27_gram159_rightRows.map Grid.ofRows
private theorem box27686_27_gram159_right_eq : splitChild? row27686Orientation.signs box27686_27_gram159_run0 0 0 1 7 (-171489191491345) true = box27686_27_gram159_right := by decide +kernel

private def box27686_27_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram159_left.bind (run row27686Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27686_27_gram160_run0 : Option (Grid 12) := box27686_27_gram160_run0Rows.map Grid.ofRows
private theorem box27686_27_gram160_run0_eq : (box27686_27_gram159_left.bind (run row27686Orientation.signs 1 0x7210)) = box27686_27_gram160_run0 := by decide +kernel

private theorem box27686_27_gram160_run : box27686_27_gram159_left.bind (run row27686Orientation.signs 1 0x7210) = box27686_27_gram160_run0 :=
  box27686_27_gram160_run0_eq

def box27686_27_gram160 : Tree 12 := .close 1 0x7210
private theorem box27686_27_gram160_checked : box27686_27_gram160.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram159_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram160_run (by decide +kernel)

private def box27686_27_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram159_right.bind (run row27686Orientation.signs 8 0x73414031a940a073a471437197417341))).map Grid.toRows)
private def box27686_27_gram161_run0 : Option (Grid 12) := box27686_27_gram161_run0Rows.map Grid.ofRows
private theorem box27686_27_gram161_run0_eq : (box27686_27_gram159_right.bind (run row27686Orientation.signs 8 0x73414031a940a073a471437197417341)) = box27686_27_gram161_run0 := by decide +kernel

private theorem box27686_27_gram161_run : box27686_27_gram159_right.bind (run row27686Orientation.signs 8 0x73414031a940a073a471437197417341) = box27686_27_gram161_run0 :=
  box27686_27_gram161_run0_eq

private def box27686_27_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram161_run0 0 0 1 10 (185008529438101) false).map Grid.toRows)
private def box27686_27_gram161_left : Option (Grid 12) := box27686_27_gram161_leftRows.map Grid.ofRows
private theorem box27686_27_gram161_left_eq : splitChild? row27686Orientation.signs box27686_27_gram161_run0 0 0 1 10 (185008529438101) false = box27686_27_gram161_left := by decide +kernel

private def box27686_27_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram161_run0 0 0 1 10 (185008529438101) true).map Grid.toRows)
private def box27686_27_gram161_right : Option (Grid 12) := box27686_27_gram161_rightRows.map Grid.ofRows
private theorem box27686_27_gram161_right_eq : splitChild? row27686Orientation.signs box27686_27_gram161_run0 0 0 1 10 (185008529438101) true = box27686_27_gram161_right := by decide +kernel

private def box27686_27_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram161_left.bind (run row27686Orientation.signs 3 0x80a380a1a451))).map Grid.toRows)
private def box27686_27_gram162_run0 : Option (Grid 12) := box27686_27_gram162_run0Rows.map Grid.ofRows
private theorem box27686_27_gram162_run0_eq : (box27686_27_gram161_left.bind (run row27686Orientation.signs 3 0x80a380a1a451)) = box27686_27_gram162_run0 := by decide +kernel

private theorem box27686_27_gram162_run : box27686_27_gram161_left.bind (run row27686Orientation.signs 3 0x80a380a1a451) = box27686_27_gram162_run0 :=
  box27686_27_gram162_run0_eq

private def box27686_27_gram162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram162_run0 0 0 1 7 (-154566060224280) false).map Grid.toRows)
private def box27686_27_gram162_left : Option (Grid 12) := box27686_27_gram162_leftRows.map Grid.ofRows
private theorem box27686_27_gram162_left_eq : splitChild? row27686Orientation.signs box27686_27_gram162_run0 0 0 1 7 (-154566060224280) false = box27686_27_gram162_left := by decide +kernel

private def box27686_27_gram162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram162_run0 0 0 1 7 (-154566060224280) true).map Grid.toRows)
private def box27686_27_gram162_right : Option (Grid 12) := box27686_27_gram162_rightRows.map Grid.ofRows
private theorem box27686_27_gram162_right_eq : splitChild? row27686Orientation.signs box27686_27_gram162_run0 0 0 1 7 (-154566060224280) true = box27686_27_gram162_right := by decide +kernel

private def box27686_27_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram162_left.bind (run row27686Orientation.signs 30 0x73a9a9b8ba81b198b193b397b7a8b783ba81b3988793b193987391739740b39887a381a3a97398739073a341703140319870974087a3437173417031))).map Grid.toRows)
private def box27686_27_gram163_run0 : Option (Grid 12) := box27686_27_gram163_run0Rows.map Grid.ofRows
private theorem box27686_27_gram163_run0_eq : (box27686_27_gram162_left.bind (run row27686Orientation.signs 30 0x73a9a9b8ba81b198b193b397b7a8b783ba81b3988793b193987391739740b39887a381a3a97398739073a341703140319870974087a3437173417031)) = box27686_27_gram163_run0 := by decide +kernel

private theorem box27686_27_gram163_run : box27686_27_gram162_left.bind (run row27686Orientation.signs 30 0x73a9a9b8ba81b198b193b397b7a8b783ba81b3988793b193987391739740b39887a381a3a97398739073a341703140319870974087a3437173417031) = box27686_27_gram163_run0 :=
  box27686_27_gram163_run0_eq

def box27686_27_gram163 : Tree 12 := .close 30 0x73a9a9b8ba81b198b193b397b7a8b783ba81b3988793b193987391739740b39887a381a3a97398739073a341703140319870974087a3437173417031
private theorem box27686_27_gram163_checked : box27686_27_gram163.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram162_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram163_run (by decide +kernel)

private def box27686_27_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram162_right.bind (run row27686Orientation.signs 32 0x803181b9b1a5917497a391a381a380a39873b573a341a490b3a973a9a9b8b7a88091ba81b1988793b193a973987391739740b39887a381a398739073a341a031703140319740981087a3914375a1a371437173417031))).map Grid.toRows)
private def box27686_27_gram164_run0 : Option (Grid 12) := box27686_27_gram164_run0Rows.map Grid.ofRows
private theorem box27686_27_gram164_run0_eq : (box27686_27_gram162_right.bind (run row27686Orientation.signs 32 0x803181b9b1a5917497a391a381a380a39873b573a341a490b3a973a9a9b8b7a88091ba81b1988793b193a973987391739740b39887a381a398739073a341a031703140319740981087a3914375a1a371437173417031)) = box27686_27_gram164_run0 := by decide +kernel

private def box27686_27_gram164_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram164_run0.bind (run row27686Orientation.signs 11 0x803181b9b1a5917497a391a381a380a39873b573a341))).map Grid.toRows)
private def box27686_27_gram164_run32 : Option (Grid 12) := box27686_27_gram164_run32Rows.map Grid.ofRows
private theorem box27686_27_gram164_run32_eq : (box27686_27_gram164_run0.bind (run row27686Orientation.signs 11 0x803181b9b1a5917497a391a381a380a39873b573a341)) = box27686_27_gram164_run32 := by decide +kernel

private theorem box27686_27_gram164_run : box27686_27_gram162_right.bind (run row27686Orientation.signs 43 0x803181b9b1a5917497a391a381a380a39873b573a341a490b3a973a9a9b8b7a88091ba81b1988793b193a973987391739740b39887a381a398739073a341a031703140319740981087a3914375a1a371437173417031) = box27686_27_gram164_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x803181b9b1a5917497a391a381a380a39873b573a341a490b3a973a9a9b8b7a88091ba81b1988793b193a973987391739740b39887a381a398739073a341a031703140319740981087a3914375a1a371437173417031 box27686_27_gram164_run0_eq (box27686_27_gram164_run32_eq)

def box27686_27_gram164 : Tree 12 := .close 43 0x803181b9b1a5917497a391a381a380a39873b573a341a490b3a973a9a9b8b7a88091ba81b1988793b193a973987391739740b39887a381a398739073a341a031703140319740981087a3914375a1a371437173417031
private theorem box27686_27_gram164_checked : box27686_27_gram164.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram162_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram164_run (by decide +kernel)

def box27686_27_gram162 : Tree 12 := .split 3 0x80a380a1a451 1 7 (-154566060224280) box27686_27_gram163 box27686_27_gram164
private theorem box27686_27_gram162_checked : box27686_27_gram162.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram161_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram162_run box27686_27_gram162_left_eq box27686_27_gram162_right_eq box27686_27_gram163_checked box27686_27_gram164_checked

private def box27686_27_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram161_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_27_gram165_run0 : Option (Grid 12) := box27686_27_gram165_run0Rows.map Grid.ofRows
private theorem box27686_27_gram165_run0_eq : (box27686_27_gram161_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_27_gram165_run0 := by decide +kernel

private theorem box27686_27_gram165_run : box27686_27_gram161_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_27_gram165_run0 :=
  box27686_27_gram165_run0_eq

def box27686_27_gram165 : Tree 12 := .close 1 0xa031
private theorem box27686_27_gram165_checked : box27686_27_gram165.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram161_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram165_run (by decide +kernel)

def box27686_27_gram161 : Tree 12 := .split 8 0x73414031a940a073a471437197417341 1 10 (185008529438101) box27686_27_gram162 box27686_27_gram165
private theorem box27686_27_gram161_checked : box27686_27_gram161.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram159_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram161_run box27686_27_gram161_left_eq box27686_27_gram161_right_eq box27686_27_gram162_checked box27686_27_gram165_checked

def box27686_27_gram159 : Tree 12 := .split 9 0x43755471713070a3a931a03175a371a3a351 1 7 (-171489191491345) box27686_27_gram160 box27686_27_gram161
private theorem box27686_27_gram159_checked : box27686_27_gram159.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram119_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram159_run box27686_27_gram159_left_eq box27686_27_gram159_right_eq box27686_27_gram160_checked box27686_27_gram161_checked

def box27686_27_gram119 : Tree 12 := .split 1 0x75a3 1 10 (163777510561230) box27686_27_gram120 box27686_27_gram159
theorem box27686_27_gram119_checked : box27686_27_gram119.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram118_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram119_run box27686_27_gram119_left_eq box27686_27_gram119_right_eq box27686_27_gram120_checked box27686_27_gram159_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
