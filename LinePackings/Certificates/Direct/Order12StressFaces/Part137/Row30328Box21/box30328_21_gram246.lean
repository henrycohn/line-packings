module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box21.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box21.Bounds

/-! # Gram checks for row 30328 on coherence interval 21

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_21_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram245_left.bind (run row30328Orientation.signs 2 0x31202150))).map Grid.toRows)
private def box30328_21_gram246_run0 : Option (Grid 12) := box30328_21_gram246_run0Rows.map Grid.ofRows
private theorem box30328_21_gram246_run0_eq : (box30328_21_gram245_left.bind (run row30328Orientation.signs 2 0x31202150)) = box30328_21_gram246_run0 := by decide +kernel

private theorem box30328_21_gram246_run : box30328_21_gram245_left.bind (run row30328Orientation.signs 2 0x31202150) = box30328_21_gram246_run0 :=
  box30328_21_gram246_run0_eq

private def box30328_21_gram246_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram246_run0 0 0 5 7 (-144809477712410) false).map Grid.toRows)
private def box30328_21_gram246_left : Option (Grid 12) := box30328_21_gram246_leftRows.map Grid.ofRows
private theorem box30328_21_gram246_left_eq : splitChild? row30328Orientation.signs box30328_21_gram246_run0 0 0 5 7 (-144809477712410) false = box30328_21_gram246_left := by decide +kernel

private def box30328_21_gram246_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram246_run0 0 0 5 7 (-144809477712410) true).map Grid.toRows)
private def box30328_21_gram246_right : Option (Grid 12) := box30328_21_gram246_rightRows.map Grid.ofRows
private theorem box30328_21_gram246_right_eq : splitChild? row30328Orientation.signs box30328_21_gram246_run0 0 0 5 7 (-144809477712410) true = box30328_21_gram246_right := by decide +kernel

private def box30328_21_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram246_left.bind (run row30328Orientation.signs 7 0x72a0a0b5b052a051a1b5b2a5ba75))).map Grid.toRows)
private def box30328_21_gram247_run0 : Option (Grid 12) := box30328_21_gram247_run0Rows.map Grid.ofRows
private theorem box30328_21_gram247_run0_eq : (box30328_21_gram246_left.bind (run row30328Orientation.signs 7 0x72a0a0b5b052a051a1b5b2a5ba75)) = box30328_21_gram247_run0 := by decide +kernel

private theorem box30328_21_gram247_run : box30328_21_gram246_left.bind (run row30328Orientation.signs 7 0x72a0a0b5b052a051a1b5b2a5ba75) = box30328_21_gram247_run0 :=
  box30328_21_gram247_run0_eq

private def box30328_21_gram247_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram247_run0 0 0 0 7 (104969822908416) false).map Grid.toRows)
private def box30328_21_gram247_left : Option (Grid 12) := box30328_21_gram247_leftRows.map Grid.ofRows
private theorem box30328_21_gram247_left_eq : splitChild? row30328Orientation.signs box30328_21_gram247_run0 0 0 0 7 (104969822908416) false = box30328_21_gram247_left := by decide +kernel

private def box30328_21_gram247_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram247_run0 0 0 0 7 (104969822908416) true).map Grid.toRows)
private def box30328_21_gram247_right : Option (Grid 12) := box30328_21_gram247_rightRows.map Grid.ofRows
private theorem box30328_21_gram247_right_eq : splitChild? row30328Orientation.signs box30328_21_gram247_run0 0 0 0 7 (104969822908416) true = box30328_21_gram247_right := by decide +kernel

private def box30328_21_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram247_left.bind (run row30328Orientation.signs 32 0x6532657063b860b880b665838073865363726072b0715320b310321063b853b7b1a58675a17587656572b3a031707120721031b7a0b772b571a5b052a051a1b0b3a0b2a0a3707120a0b7b0a772b5b052a051a120b210a0b7b0a7b052a051b210a1b7b0a771a57120))).map Grid.toRows)
private def box30328_21_gram248_run0 : Option (Grid 12) := box30328_21_gram248_run0Rows.map Grid.ofRows
private theorem box30328_21_gram248_run0_eq : (box30328_21_gram247_left.bind (run row30328Orientation.signs 32 0x6532657063b860b880b665838073865363726072b0715320b310321063b853b7b1a58675a17587656572b3a031707120721031b7a0b772b571a5b052a051a1b0b3a0b2a0a3707120a0b7b0a772b5b052a051a120b210a0b7b0a7b052a051b210a1b7b0a771a57120)) = box30328_21_gram248_run0 := by decide +kernel

private def box30328_21_gram248_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram248_run0.bind (run row30328Orientation.signs 20 0x6532657063b860b880b665838073865363726072b0715320b310321063b853b7b1a58675a1758765))).map Grid.toRows)
private def box30328_21_gram248_run32 : Option (Grid 12) := box30328_21_gram248_run32Rows.map Grid.ofRows
private theorem box30328_21_gram248_run32_eq : (box30328_21_gram248_run0.bind (run row30328Orientation.signs 20 0x6532657063b860b880b665838073865363726072b0715320b310321063b853b7b1a58675a1758765)) = box30328_21_gram248_run32 := by decide +kernel

private theorem box30328_21_gram248_run : box30328_21_gram247_left.bind (run row30328Orientation.signs 52 0x6532657063b860b880b665838073865363726072b0715320b310321063b853b7b1a58675a17587656572b3a031707120721031b7a0b772b571a5b052a051a1b0b3a0b2a0a3707120a0b7b0a772b5b052a051a120b210a0b7b0a7b052a051b210a1b7b0a771a57120) = box30328_21_gram248_run32 :=
  run_from_eq row30328Orientation.signs 32 20 0x6532657063b860b880b665838073865363726072b0715320b310321063b853b7b1a58675a17587656572b3a031707120721031b7a0b772b571a5b052a051a1b0b3a0b2a0a3707120a0b7b0a772b5b052a051a120b210a0b7b0a7b052a051b210a1b7b0a771a57120 box30328_21_gram248_run0_eq (box30328_21_gram248_run32_eq)

def box30328_21_gram248 : Tree 12 := .close 52 0x6532657063b860b880b665838073865363726072b0715320b310321063b853b7b1a58675a17587656572b3a031707120721031b7a0b772b571a5b052a051a1b0b3a0b2a0a3707120a0b7b0a772b5b052a051a120b210a0b7b0a7b052a051b210a1b7b0a771a57120
private theorem box30328_21_gram248_checked : box30328_21_gram248.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram247_left = true :=
  Tree.checkToFrom_close_eq box30328_21_gram248_run (by decide +kernel)

private def box30328_21_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram247_right.bind (run row30328Orientation.signs 32 0x53b731b771a5a1b071b0b3a072b5b073a372a072b052a051a1b0b3a0b2a072a072b5b073a072b052a051a1b0b3a0b2a072a0b073a372a072b052a051a1b0b3a0b2a072a032a0b073a372a072b052a051a1b0b3a0b2a072a032a0b073a372a072b052a051b3a0b2a072a03270a120b073a372a072b052b271a051b3a072a03270a120b0a771a5a372a072b052b271a05172a03270a12071a5a072a05172a0a120a072a05172a0a120a07272a07120a073a0727230))).map Grid.toRows)
private def box30328_21_gram249_run0 : Option (Grid 12) := box30328_21_gram249_run0Rows.map Grid.ofRows
private theorem box30328_21_gram249_run0_eq : (box30328_21_gram247_right.bind (run row30328Orientation.signs 32 0x53b731b771a5a1b071b0b3a072b5b073a372a072b052a051a1b0b3a0b2a072a072b5b073a072b052a051a1b0b3a0b2a072a0b073a372a072b052a051a1b0b3a0b2a072a032a0b073a372a072b052a051a1b0b3a0b2a072a032a0b073a372a072b052a051b3a0b2a072a03270a120b073a372a072b052b271a051b3a072a03270a120b0a771a5a372a072b052b271a05172a03270a12071a5a072a05172a0a120a072a05172a0a120a07272a07120a073a0727230)) = box30328_21_gram249_run0 := by decide +kernel

private def box30328_21_gram249_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram249_run0.bind (run row30328Orientation.signs 32 0x53b731b771a5a1b071b0b3a072b5b073a372a072b052a051a1b0b3a0b2a072a072b5b073a072b052a051a1b0b3a0b2a072a0b073a372a072b052a051a1b0b3a0b2a072a032a0b073a372a072b052a051a1b0b3a0b2a072a032a0b073a372a072b052a051b3a0b2a072a03270a120b073a372a072))).map Grid.toRows)
private def box30328_21_gram249_run32 : Option (Grid 12) := box30328_21_gram249_run32Rows.map Grid.ofRows
private theorem box30328_21_gram249_run32_eq : (box30328_21_gram249_run0.bind (run row30328Orientation.signs 32 0x53b731b771a5a1b071b0b3a072b5b073a372a072b052a051a1b0b3a0b2a072a072b5b073a072b052a051a1b0b3a0b2a072a0b073a372a072b052a051a1b0b3a0b2a072a032a0b073a372a072b052a051a1b0b3a0b2a072a032a0b073a372a072b052a051b3a0b2a072a03270a120b073a372a072)) = box30328_21_gram249_run32 := by decide +kernel

private def box30328_21_gram249_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram249_run32.bind (run row30328Orientation.signs 26 0x53b731b771a5a1b071b0b3a072b5b073a372a072b052a051a1b0b3a0b2a072a072b5b073a072b052a051a1b0b3a0b2a072a0b073))).map Grid.toRows)
private def box30328_21_gram249_run64 : Option (Grid 12) := box30328_21_gram249_run64Rows.map Grid.ofRows
private theorem box30328_21_gram249_run64_eq : (box30328_21_gram249_run32.bind (run row30328Orientation.signs 26 0x53b731b771a5a1b071b0b3a072b5b073a372a072b052a051a1b0b3a0b2a072a072b5b073a072b052a051a1b0b3a0b2a072a0b073)) = box30328_21_gram249_run64 := by decide +kernel

private theorem box30328_21_gram249_run : box30328_21_gram247_right.bind (run row30328Orientation.signs 90 0x53b731b771a5a1b071b0b3a072b5b073a372a072b052a051a1b0b3a0b2a072a072b5b073a072b052a051a1b0b3a0b2a072a0b073a372a072b052a051a1b0b3a0b2a072a032a0b073a372a072b052a051a1b0b3a0b2a072a032a0b073a372a072b052a051b3a0b2a072a03270a120b073a372a072b052b271a051b3a072a03270a120b0a771a5a372a072b052b271a05172a03270a12071a5a072a05172a0a120a072a05172a0a120a07272a07120a073a0727230) = box30328_21_gram249_run64 :=
  run_from_eq row30328Orientation.signs 32 58 0x53b731b771a5a1b071b0b3a072b5b073a372a072b052a051a1b0b3a0b2a072a072b5b073a072b052a051a1b0b3a0b2a072a0b073a372a072b052a051a1b0b3a0b2a072a032a0b073a372a072b052a051a1b0b3a0b2a072a032a0b073a372a072b052a051b3a0b2a072a03270a120b073a372a072b052b271a051b3a072a03270a120b0a771a5a372a072b052b271a05172a03270a12071a5a072a05172a0a120a072a05172a0a120a07272a07120a073a0727230 box30328_21_gram249_run0_eq (run_from_eq row30328Orientation.signs 32 26 0x53b731b771a5a1b071b0b3a072b5b073a372a072b052a051a1b0b3a0b2a072a072b5b073a072b052a051a1b0b3a0b2a072a0b073a372a072b052a051a1b0b3a0b2a072a032a0b073a372a072b052a051a1b0b3a0b2a072a032a0b073a372a072b052a051b3a0b2a072a03270a120b073a372a072 box30328_21_gram249_run32_eq (box30328_21_gram249_run64_eq))

private def box30328_21_gram249_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram249_run64 0 0 0 5 (127832457398717) false).map Grid.toRows)
private def box30328_21_gram249_left : Option (Grid 12) := box30328_21_gram249_leftRows.map Grid.ofRows
private theorem box30328_21_gram249_left_eq : splitChild? row30328Orientation.signs box30328_21_gram249_run64 0 0 0 5 (127832457398717) false = box30328_21_gram249_left := by decide +kernel

private def box30328_21_gram249_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram249_run64 0 0 0 5 (127832457398717) true).map Grid.toRows)
private def box30328_21_gram249_right : Option (Grid 12) := box30328_21_gram249_rightRows.map Grid.ofRows
private theorem box30328_21_gram249_right_eq : splitChild? row30328Orientation.signs box30328_21_gram249_run64 0 0 0 5 (127832457398717) true = box30328_21_gram249_right := by decide +kernel

private def box30328_21_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram249_left.bind (run row30328Orientation.signs 14 0x65838653657263727251537071507130532031207210321031702150))).map Grid.toRows)
private def box30328_21_gram250_run0 : Option (Grid 12) := box30328_21_gram250_run0Rows.map Grid.ofRows
private theorem box30328_21_gram250_run0_eq : (box30328_21_gram249_left.bind (run row30328Orientation.signs 14 0x65838653657263727251537071507130532031207210321031702150)) = box30328_21_gram250_run0 := by decide +kernel

private theorem box30328_21_gram250_run : box30328_21_gram249_left.bind (run row30328Orientation.signs 14 0x65838653657263727251537071507130532031207210321031702150) = box30328_21_gram250_run0 :=
  box30328_21_gram250_run0_eq

def box30328_21_gram250 : Tree 12 := .close 14 0x65838653657263727251537071507130532031207210321031702150
private theorem box30328_21_gram250_checked : box30328_21_gram250.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram249_left = true :=
  Tree.checkToFrom_close_eq box30328_21_gram250_run (by decide +kernel)

private def box30328_21_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram249_right.bind (run row30328Orientation.signs 32 0x605260b880b66583867380736372876286a072a05310321063b882b686738073a8538753a2538253a672a3726372a072607272a08230532031203210a8b753b7b07380738753a072b052a05172a0b370317021505320))).map Grid.toRows)
private def box30328_21_gram251_run0 : Option (Grid 12) := box30328_21_gram251_run0Rows.map Grid.ofRows
private theorem box30328_21_gram251_run0_eq : (box30328_21_gram249_right.bind (run row30328Orientation.signs 32 0x605260b880b66583867380736372876286a072a05310321063b882b686738073a8538753a2538253a672a3726372a072607272a08230532031203210a8b753b7b07380738753a072b052a05172a0b370317021505320)) = box30328_21_gram251_run0 := by decide +kernel

private def box30328_21_gram251_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram251_run0.bind (run row30328Orientation.signs 11 0x605260b880b66583867380736372876286a072a05310))).map Grid.toRows)
private def box30328_21_gram251_run32 : Option (Grid 12) := box30328_21_gram251_run32Rows.map Grid.ofRows
private theorem box30328_21_gram251_run32_eq : (box30328_21_gram251_run0.bind (run row30328Orientation.signs 11 0x605260b880b66583867380736372876286a072a05310)) = box30328_21_gram251_run32 := by decide +kernel

private theorem box30328_21_gram251_run : box30328_21_gram249_right.bind (run row30328Orientation.signs 43 0x605260b880b66583867380736372876286a072a05310321063b882b686738073a8538753a2538253a672a3726372a072607272a08230532031203210a8b753b7b07380738753a072b052a05172a0b370317021505320) = box30328_21_gram251_run32 :=
  run_from_eq row30328Orientation.signs 32 11 0x605260b880b66583867380736372876286a072a05310321063b882b686738073a8538753a2538253a672a3726372a072607272a08230532031203210a8b753b7b07380738753a072b052a05172a0b370317021505320 box30328_21_gram251_run0_eq (box30328_21_gram251_run32_eq)

def box30328_21_gram251 : Tree 12 := .close 43 0x605260b880b66583867380736372876286a072a05310321063b882b686738073a8538753a2538253a672a3726372a072607272a08230532031203210a8b753b7b07380738753a072b052a05172a0b370317021505320
private theorem box30328_21_gram251_checked : box30328_21_gram251.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram249_right = true :=
  Tree.checkToFrom_close_eq box30328_21_gram251_run (by decide +kernel)

def box30328_21_gram249 : Tree 12 := .split 90 0x53b731b771a5a1b071b0b3a072b5b073a372a072b052a051a1b0b3a0b2a072a072b5b073a072b052a051a1b0b3a0b2a072a0b073a372a072b052a051a1b0b3a0b2a072a032a0b073a372a072b052a051a1b0b3a0b2a072a032a0b073a372a072b052a051b3a0b2a072a03270a120b073a372a072b052b271a051b3a072a03270a120b0a771a5a372a072b052b271a05172a03270a12071a5a072a05172a0a120a072a05172a0a120a07272a07120a073a0727230 0 5 (127832457398717) box30328_21_gram250 box30328_21_gram251
private theorem box30328_21_gram249_checked : box30328_21_gram249.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram247_right = true :=
  Tree.checkToFrom_split_eq box30328_21_gram249_run box30328_21_gram249_left_eq box30328_21_gram249_right_eq box30328_21_gram250_checked box30328_21_gram251_checked

def box30328_21_gram247 : Tree 12 := .split 7 0x72a0a0b5b052a051a1b5b2a5ba75 0 7 (104969822908416) box30328_21_gram248 box30328_21_gram249
private theorem box30328_21_gram247_checked : box30328_21_gram247.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram246_left = true :=
  Tree.checkToFrom_split_eq box30328_21_gram247_run box30328_21_gram247_left_eq box30328_21_gram247_right_eq box30328_21_gram248_checked box30328_21_gram249_checked

private def box30328_21_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram246_right.bind (run row30328Orientation.signs 27 0xa07575a0a0b7a0b5b052b210b0a7a051a120a0b7b052b210b0a7a051a120a0b7b052b2a6a67272a0a0b7b052b2a6a0b5a6b7b0a7ba75))).map Grid.toRows)
private def box30328_21_gram252_run0 : Option (Grid 12) := box30328_21_gram252_run0Rows.map Grid.ofRows
private theorem box30328_21_gram252_run0_eq : (box30328_21_gram246_right.bind (run row30328Orientation.signs 27 0xa07575a0a0b7a0b5b052b210b0a7a051a120a0b7b052b210b0a7a051a120a0b7b052b2a6a67272a0a0b7b052b2a6a0b5a6b7b0a7ba75)) = box30328_21_gram252_run0 := by decide +kernel

private theorem box30328_21_gram252_run : box30328_21_gram246_right.bind (run row30328Orientation.signs 27 0xa07575a0a0b7a0b5b052b210b0a7a051a120a0b7b052b210b0a7a051a120a0b7b052b2a6a67272a0a0b7b052b2a6a0b5a6b7b0a7ba75) = box30328_21_gram252_run0 :=
  box30328_21_gram252_run0_eq

def box30328_21_gram252 : Tree 12 := .close 27 0xa07575a0a0b7a0b5b052b210b0a7a051a120a0b7b052b210b0a7a051a120a0b7b052b2a6a67272a0a0b7b052b2a6a0b5a6b7b0a7ba75
private theorem box30328_21_gram252_checked : box30328_21_gram252.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram246_right = true :=
  Tree.checkToFrom_close_eq box30328_21_gram252_run (by decide +kernel)

def box30328_21_gram246 : Tree 12 := .split 2 0x31202150 5 7 (-144809477712410) box30328_21_gram247 box30328_21_gram252
theorem box30328_21_gram246_checked : box30328_21_gram246.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram245_left = true :=
  Tree.checkToFrom_split_eq box30328_21_gram246_run box30328_21_gram246_left_eq box30328_21_gram246_right_eq box30328_21_gram247_checked box30328_21_gram252_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
