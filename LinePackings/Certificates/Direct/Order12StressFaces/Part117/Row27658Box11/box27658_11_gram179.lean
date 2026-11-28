module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box11.Bounds

/-! # Gram checks for row 27658 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27658_11_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram161_right.bind (run row27658Orientation.signs 5 0xb0848672807182707310))).map Grid.toRows)
private def box27658_11_gram179_run0 : Option (Grid 12) := box27658_11_gram179_run0Rows.map Grid.ofRows
private theorem box27658_11_gram179_run0_eq : (box27658_11_gram161_right.bind (run row27658Orientation.signs 5 0xb0848672807182707310)) = box27658_11_gram179_run0 := by decide +kernel

private theorem box27658_11_gram179_run : box27658_11_gram161_right.bind (run row27658Orientation.signs 5 0xb0848672807182707310) = box27658_11_gram179_run0 :=
  box27658_11_gram179_run0_eq

private def box27658_11_gram179_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_11_gram179_run0 0 0 1 7 (-79306309678434) false).map Grid.toRows)
private def box27658_11_gram179_left : Option (Grid 12) := box27658_11_gram179_leftRows.map Grid.ofRows
private theorem box27658_11_gram179_left_eq : splitChild? row27658Orientation.signs box27658_11_gram179_run0 0 0 1 7 (-79306309678434) false = box27658_11_gram179_left := by decide +kernel

private def box27658_11_gram179_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_11_gram179_run0 0 0 1 7 (-79306309678434) true).map Grid.toRows)
private def box27658_11_gram179_right : Option (Grid 12) := box27658_11_gram179_rightRows.map Grid.ofRows
private theorem box27658_11_gram179_right_eq : splitChild? row27658Orientation.signs box27658_11_gram179_run0 0 0 1 7 (-79306309678434) true = box27658_11_gram179_right := by decide +kernel

private def box27658_11_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram179_left.bind (run row27658Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27658_11_gram180_run0 : Option (Grid 12) := box27658_11_gram180_run0Rows.map Grid.ofRows
private theorem box27658_11_gram180_run0_eq : (box27658_11_gram179_left.bind (run row27658Orientation.signs 1 0x7210)) = box27658_11_gram180_run0 := by decide +kernel

private theorem box27658_11_gram180_run : box27658_11_gram179_left.bind (run row27658Orientation.signs 1 0x7210) = box27658_11_gram180_run0 :=
  box27658_11_gram180_run0_eq

def box27658_11_gram180 : Tree 12 := .close 1 0x7210
private theorem box27658_11_gram180_checked : box27658_11_gram180.checkToFrom row27658Orientation.signs (fun _ => false) box27658_11_gram179_left = true :=
  Tree.checkToFrom_close_eq box27658_11_gram180_run (by decide +kernel)

private def box27658_11_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram179_right.bind (run row27658Orientation.signs 16 0xb19391749740905395409140b08397539053534140319540b384547143715071))).map Grid.toRows)
private def box27658_11_gram181_run0 : Option (Grid 12) := box27658_11_gram181_run0Rows.map Grid.ofRows
private theorem box27658_11_gram181_run0_eq : (box27658_11_gram179_right.bind (run row27658Orientation.signs 16 0xb19391749740905395409140b08397539053534140319540b384547143715071)) = box27658_11_gram181_run0 := by decide +kernel

private theorem box27658_11_gram181_run : box27658_11_gram179_right.bind (run row27658Orientation.signs 16 0xb19391749740905395409140b08397539053534140319540b384547143715071) = box27658_11_gram181_run0 :=
  box27658_11_gram181_run0_eq

private def box27658_11_gram181_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_11_gram181_run0 0 0 0 7 (129978798661833) false).map Grid.toRows)
private def box27658_11_gram181_left : Option (Grid 12) := box27658_11_gram181_leftRows.map Grid.ofRows
private theorem box27658_11_gram181_left_eq : splitChild? row27658Orientation.signs box27658_11_gram181_run0 0 0 0 7 (129978798661833) false = box27658_11_gram181_left := by decide +kernel

private def box27658_11_gram181_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_11_gram181_run0 0 0 0 7 (129978798661833) true).map Grid.toRows)
private def box27658_11_gram181_right : Option (Grid 12) := box27658_11_gram181_rightRows.map Grid.ofRows
private theorem box27658_11_gram181_right_eq : splitChild? row27658Orientation.signs box27658_11_gram181_run0 0 0 0 7 (129978798661833) true = box27658_11_gram181_right := by decide +kernel

private def box27658_11_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram181_left.bind (run row27658Orientation.signs 13 0xb5909540b781b740b193b08353414031b3849174437197407310))).map Grid.toRows)
private def box27658_11_gram182_run0 : Option (Grid 12) := box27658_11_gram182_run0Rows.map Grid.ofRows
private theorem box27658_11_gram182_run0_eq : (box27658_11_gram181_left.bind (run row27658Orientation.signs 13 0xb5909540b781b740b193b08353414031b3849174437197407310)) = box27658_11_gram182_run0 := by decide +kernel

private theorem box27658_11_gram182_run : box27658_11_gram181_left.bind (run row27658Orientation.signs 13 0xb5909540b781b740b193b08353414031b3849174437197407310) = box27658_11_gram182_run0 :=
  box27658_11_gram182_run0_eq

private def box27658_11_gram182_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_11_gram182_run0 0 0 1 7 (-74790278323903) false).map Grid.toRows)
private def box27658_11_gram182_left : Option (Grid 12) := box27658_11_gram182_leftRows.map Grid.ofRows
private theorem box27658_11_gram182_left_eq : splitChild? row27658Orientation.signs box27658_11_gram182_run0 0 0 1 7 (-74790278323903) false = box27658_11_gram182_left := by decide +kernel

private def box27658_11_gram182_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_11_gram182_run0 0 0 1 7 (-74790278323903) true).map Grid.toRows)
private def box27658_11_gram182_right : Option (Grid 12) := box27658_11_gram182_rightRows.map Grid.ofRows
private theorem box27658_11_gram182_right_eq : splitChild? row27658Orientation.signs box27658_11_gram182_run0 0 0 1 7 (-74790278323903) true = box27658_11_gram182_right := by decide +kernel

private def box27658_11_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram182_left.bind (run row27658Orientation.signs 23 0x21755263635265bab5a6b695b593657352735341954065bab384b673905376325471437150714071327021707310))).map Grid.toRows)
private def box27658_11_gram183_run0 : Option (Grid 12) := box27658_11_gram183_run0Rows.map Grid.ofRows
private theorem box27658_11_gram183_run0_eq : (box27658_11_gram182_left.bind (run row27658Orientation.signs 23 0x21755263635265bab5a6b695b593657352735341954065bab384b673905376325471437150714071327021707310)) = box27658_11_gram183_run0 := by decide +kernel

private theorem box27658_11_gram183_run : box27658_11_gram182_left.bind (run row27658Orientation.signs 23 0x21755263635265bab5a6b695b593657352735341954065bab384b673905376325471437150714071327021707310) = box27658_11_gram183_run0 :=
  box27658_11_gram183_run0_eq

def box27658_11_gram183 : Tree 12 := .close 23 0x21755263635265bab5a6b695b593657352735341954065bab384b673905376325471437150714071327021707310
private theorem box27658_11_gram183_checked : box27658_11_gram183.checkToFrom row27658Orientation.signs (fun _ => false) box27658_11_gram182_left = true :=
  Tree.checkToFrom_close_eq box27658_11_gram183_run (by decide +kernel)

private def box27658_11_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram182_right.bind (run row27658Orientation.signs 13 0xb5939540905395409053b781534140319540b384547143715071))).map Grid.toRows)
private def box27658_11_gram184_run0 : Option (Grid 12) := box27658_11_gram184_run0Rows.map Grid.ofRows
private theorem box27658_11_gram184_run0_eq : (box27658_11_gram182_right.bind (run row27658Orientation.signs 13 0xb5939540905395409053b781534140319540b384547143715071)) = box27658_11_gram184_run0 := by decide +kernel

private theorem box27658_11_gram184_run : box27658_11_gram182_right.bind (run row27658Orientation.signs 13 0xb5939540905395409053b781534140319540b384547143715071) = box27658_11_gram184_run0 :=
  box27658_11_gram184_run0_eq

private def box27658_11_gram184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_11_gram184_run0 0 0 0 7 (127253016066954) false).map Grid.toRows)
private def box27658_11_gram184_left : Option (Grid 12) := box27658_11_gram184_leftRows.map Grid.ofRows
private theorem box27658_11_gram184_left_eq : splitChild? row27658Orientation.signs box27658_11_gram184_run0 0 0 0 7 (127253016066954) false = box27658_11_gram184_left := by decide +kernel

private def box27658_11_gram184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_11_gram184_run0 0 0 0 7 (127253016066954) true).map Grid.toRows)
private def box27658_11_gram184_right : Option (Grid 12) := box27658_11_gram184_rightRows.map Grid.ofRows
private theorem box27658_11_gram184_right_eq : splitChild? row27658Orientation.signs box27658_11_gram184_run0 0 0 0 7 (127253016066954) true = box27658_11_gram184_right := by decide +kernel

private def box27658_11_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram184_left.bind (run row27658Orientation.signs 14 0x954065bab695b593653253414031b384527343719870327097407310))).map Grid.toRows)
private def box27658_11_gram185_run0 : Option (Grid 12) := box27658_11_gram185_run0Rows.map Grid.ofRows
private theorem box27658_11_gram185_run0_eq : (box27658_11_gram184_left.bind (run row27658Orientation.signs 14 0x954065bab695b593653253414031b384527343719870327097407310)) = box27658_11_gram185_run0 := by decide +kernel

private theorem box27658_11_gram185_run : box27658_11_gram184_left.bind (run row27658Orientation.signs 14 0x954065bab695b593653253414031b384527343719870327097407310) = box27658_11_gram185_run0 :=
  box27658_11_gram185_run0_eq

private def box27658_11_gram185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_11_gram185_run0 0 0 1 7 (-72532262646638) false).map Grid.toRows)
private def box27658_11_gram185_left : Option (Grid 12) := box27658_11_gram185_leftRows.map Grid.ofRows
private theorem box27658_11_gram185_left_eq : splitChild? row27658Orientation.signs box27658_11_gram185_run0 0 0 1 7 (-72532262646638) false = box27658_11_gram185_left := by decide +kernel

private def box27658_11_gram185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_11_gram185_run0 0 0 1 7 (-72532262646638) true).map Grid.toRows)
private def box27658_11_gram185_right : Option (Grid 12) := box27658_11_gram185_rightRows.map Grid.ofRows
private theorem box27658_11_gram185_right_eq : splitChild? row27658Orientation.signs box27658_11_gram185_run0 0 0 1 7 (-72532262646638) true = box27658_11_gram185_right := by decide +kernel

private def box27658_11_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram185_left.bind (run row27658Orientation.signs 32 0x21b881b6b296b176b6a5617592652174b593b193b683527392536532b78186715341862182704270954065ba86b9b5a6b6a5b69598756175b384b184917465735273617390537632857184715471437182718071507140714231327021707310))).map Grid.toRows)
private def box27658_11_gram186_run0 : Option (Grid 12) := box27658_11_gram186_run0Rows.map Grid.ofRows
private theorem box27658_11_gram186_run0_eq : (box27658_11_gram185_left.bind (run row27658Orientation.signs 32 0x21b881b6b296b176b6a5617592652174b593b193b683527392536532b78186715341862182704270954065ba86b9b5a6b6a5b69598756175b384b184917465735273617390537632857184715471437182718071507140714231327021707310)) = box27658_11_gram186_run0 := by decide +kernel

private def box27658_11_gram186_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram186_run0.bind (run row27658Orientation.signs 16 0x21b881b6b296b176b6a5617592652174b593b193b683527392536532b7818671))).map Grid.toRows)
private def box27658_11_gram186_run32 : Option (Grid 12) := box27658_11_gram186_run32Rows.map Grid.ofRows
private theorem box27658_11_gram186_run32_eq : (box27658_11_gram186_run0.bind (run row27658Orientation.signs 16 0x21b881b6b296b176b6a5617592652174b593b193b683527392536532b7818671)) = box27658_11_gram186_run32 := by decide +kernel

private theorem box27658_11_gram186_run : box27658_11_gram185_left.bind (run row27658Orientation.signs 48 0x21b881b6b296b176b6a5617592652174b593b193b683527392536532b78186715341862182704270954065ba86b9b5a6b6a5b69598756175b384b184917465735273617390537632857184715471437182718071507140714231327021707310) = box27658_11_gram186_run32 :=
  run_from_eq row27658Orientation.signs 32 16 0x21b881b6b296b176b6a5617592652174b593b193b683527392536532b78186715341862182704270954065ba86b9b5a6b6a5b69598756175b384b184917465735273617390537632857184715471437182718071507140714231327021707310 box27658_11_gram186_run0_eq (box27658_11_gram186_run32_eq)

def box27658_11_gram186 : Tree 12 := .close 48 0x21b881b6b296b176b6a5617592652174b593b193b683527392536532b78186715341862182704270954065ba86b9b5a6b6a5b69598756175b384b184917465735273617390537632857184715471437182718071507140714231327021707310
private theorem box27658_11_gram186_checked : box27658_11_gram186.checkToFrom row27658Orientation.signs (fun _ => false) box27658_11_gram185_left = true :=
  Tree.checkToFrom_close_eq box27658_11_gram186_run (by decide +kernel)

private def box27658_11_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram185_right.bind (run row27658Orientation.signs 24 0xb1626152b1326132b28182715271217065bab296b176b6a56175b673657381736173217392537632b781537132707310))).map Grid.toRows)
private def box27658_11_gram187_run0 : Option (Grid 12) := box27658_11_gram187_run0Rows.map Grid.ofRows
private theorem box27658_11_gram187_run0_eq : (box27658_11_gram185_right.bind (run row27658Orientation.signs 24 0xb1626152b1326132b28182715271217065bab296b176b6a56175b673657381736173217392537632b781537132707310)) = box27658_11_gram187_run0 := by decide +kernel

private theorem box27658_11_gram187_run : box27658_11_gram185_right.bind (run row27658Orientation.signs 24 0xb1626152b1326132b28182715271217065bab296b176b6a56175b673657381736173217392537632b781537132707310) = box27658_11_gram187_run0 :=
  box27658_11_gram187_run0_eq

def box27658_11_gram187 : Tree 12 := .close 24 0xb1626152b1326132b28182715271217065bab296b176b6a56175b673657381736173217392537632b781537132707310
private theorem box27658_11_gram187_checked : box27658_11_gram187.checkToFrom row27658Orientation.signs (fun _ => false) box27658_11_gram185_right = true :=
  Tree.checkToFrom_close_eq box27658_11_gram187_run (by decide +kernel)

def box27658_11_gram185 : Tree 12 := .split 14 0x954065bab695b593653253414031b384527343719870327097407310 1 7 (-72532262646638) box27658_11_gram186 box27658_11_gram187
private theorem box27658_11_gram185_checked : box27658_11_gram185.checkToFrom row27658Orientation.signs (fun _ => false) box27658_11_gram184_left = true :=
  Tree.checkToFrom_split_eq box27658_11_gram185_run box27658_11_gram185_left_eq box27658_11_gram185_right_eq box27658_11_gram186_checked box27658_11_gram187_checked

private def box27658_11_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram184_right.bind (run row27658Orientation.signs 32 0xa263a253a3b2a3526352b28165baa3b9a9b6b596b296b376b176b6a5b6956175a2659265b593b19352739253653261325341b5908270954065bab695b384b084917465735273217390537632437182718071507140713270217097407310))).map Grid.toRows)
private def box27658_11_gram188_run0 : Option (Grid 12) := box27658_11_gram188_run0Rows.map Grid.ofRows
private theorem box27658_11_gram188_run0_eq : (box27658_11_gram184_right.bind (run row27658Orientation.signs 32 0xa263a253a3b2a3526352b28165baa3b9a9b6b596b296b376b176b6a5b6956175a2659265b593b19352739253653261325341b5908270954065bab695b384b084917465735273217390537632437182718071507140713270217097407310)) = box27658_11_gram188_run0 := by decide +kernel

private def box27658_11_gram188_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram188_run0.bind (run row27658Orientation.signs 15 0xa263a253a3b2a3526352b28165baa3b9a9b6b596b296b376b176b6a5b695))).map Grid.toRows)
private def box27658_11_gram188_run32 : Option (Grid 12) := box27658_11_gram188_run32Rows.map Grid.ofRows
private theorem box27658_11_gram188_run32_eq : (box27658_11_gram188_run0.bind (run row27658Orientation.signs 15 0xa263a253a3b2a3526352b28165baa3b9a9b6b596b296b376b176b6a5b695)) = box27658_11_gram188_run32 := by decide +kernel

private theorem box27658_11_gram188_run : box27658_11_gram184_right.bind (run row27658Orientation.signs 47 0xa263a253a3b2a3526352b28165baa3b9a9b6b596b296b376b176b6a5b6956175a2659265b593b19352739253653261325341b5908270954065bab695b384b084917465735273217390537632437182718071507140713270217097407310) = box27658_11_gram188_run32 :=
  run_from_eq row27658Orientation.signs 32 15 0xa263a253a3b2a3526352b28165baa3b9a9b6b596b296b376b176b6a5b6956175a2659265b593b19352739253653261325341b5908270954065bab695b384b084917465735273217390537632437182718071507140713270217097407310 box27658_11_gram188_run0_eq (box27658_11_gram188_run32_eq)

def box27658_11_gram188 : Tree 12 := .close 47 0xa263a253a3b2a3526352b28165baa3b9a9b6b596b296b376b176b6a5b6956175a2659265b593b19352739253653261325341b5908270954065bab695b384b084917465735273217390537632437182718071507140713270217097407310
private theorem box27658_11_gram188_checked : box27658_11_gram188.checkToFrom row27658Orientation.signs (fun _ => false) box27658_11_gram184_right = true :=
  Tree.checkToFrom_close_eq box27658_11_gram188_run (by decide +kernel)

def box27658_11_gram184 : Tree 12 := .split 13 0xb5939540905395409053b781534140319540b384547143715071 0 7 (127253016066954) box27658_11_gram185 box27658_11_gram188
private theorem box27658_11_gram184_checked : box27658_11_gram184.checkToFrom row27658Orientation.signs (fun _ => false) box27658_11_gram182_right = true :=
  Tree.checkToFrom_split_eq box27658_11_gram184_run box27658_11_gram184_left_eq box27658_11_gram184_right_eq box27658_11_gram185_checked box27658_11_gram188_checked

def box27658_11_gram182 : Tree 12 := .split 13 0xb5909540b781b740b193b08353414031b3849174437197407310 1 7 (-74790278323903) box27658_11_gram183 box27658_11_gram184
private theorem box27658_11_gram182_checked : box27658_11_gram182.checkToFrom row27658Orientation.signs (fun _ => false) box27658_11_gram181_left = true :=
  Tree.checkToFrom_split_eq box27658_11_gram182_run box27658_11_gram182_left_eq box27658_11_gram182_right_eq box27658_11_gram183_checked box27658_11_gram184_checked

private def box27658_11_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram181_right.bind (run row27658Orientation.signs 32 0xb2a5a265b284526363526532b590b4904270954065bab593b083b673527353414231403182709540b384807390537632b781b281437182715071b2909270827032702170b7407310))).map Grid.toRows)
private def box27658_11_gram189_run0 : Option (Grid 12) := box27658_11_gram189_run0Rows.map Grid.ofRows
private theorem box27658_11_gram189_run0_eq : (box27658_11_gram181_right.bind (run row27658Orientation.signs 32 0xb2a5a265b284526363526532b590b4904270954065bab593b083b673527353414231403182709540b384807390537632b781b281437182715071b2909270827032702170b7407310)) = box27658_11_gram189_run0 := by decide +kernel

private def box27658_11_gram189_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram189_run0.bind (run row27658Orientation.signs 4 0xb2a5a265b2845263))).map Grid.toRows)
private def box27658_11_gram189_run32 : Option (Grid 12) := box27658_11_gram189_run32Rows.map Grid.ofRows
private theorem box27658_11_gram189_run32_eq : (box27658_11_gram189_run0.bind (run row27658Orientation.signs 4 0xb2a5a265b2845263)) = box27658_11_gram189_run32 := by decide +kernel

private theorem box27658_11_gram189_run : box27658_11_gram181_right.bind (run row27658Orientation.signs 36 0xb2a5a265b284526363526532b590b4904270954065bab593b083b673527353414231403182709540b384807390537632b781b281437182715071b2909270827032702170b7407310) = box27658_11_gram189_run32 :=
  run_from_eq row27658Orientation.signs 32 4 0xb2a5a265b284526363526532b590b4904270954065bab593b083b673527353414231403182709540b384807390537632b781b281437182715071b2909270827032702170b7407310 box27658_11_gram189_run0_eq (box27658_11_gram189_run32_eq)

def box27658_11_gram189 : Tree 12 := .close 36 0xb2a5a265b284526363526532b590b4904270954065bab593b083b673527353414231403182709540b384807390537632b781b281437182715071b2909270827032702170b7407310
private theorem box27658_11_gram189_checked : box27658_11_gram189.checkToFrom row27658Orientation.signs (fun _ => false) box27658_11_gram181_right = true :=
  Tree.checkToFrom_close_eq box27658_11_gram189_run (by decide +kernel)

def box27658_11_gram181 : Tree 12 := .split 16 0xb19391749740905395409140b08397539053534140319540b384547143715071 0 7 (129978798661833) box27658_11_gram182 box27658_11_gram189
private theorem box27658_11_gram181_checked : box27658_11_gram181.checkToFrom row27658Orientation.signs (fun _ => false) box27658_11_gram179_right = true :=
  Tree.checkToFrom_split_eq box27658_11_gram181_run box27658_11_gram181_left_eq box27658_11_gram181_right_eq box27658_11_gram182_checked box27658_11_gram189_checked

def box27658_11_gram179 : Tree 12 := .split 5 0xb0848672807182707310 1 7 (-79306309678434) box27658_11_gram180 box27658_11_gram181
theorem box27658_11_gram179_checked : box27658_11_gram179.checkToFrom row27658Orientation.signs (fun _ => false) box27658_11_gram161_right = true :=
  Tree.checkToFrom_split_eq box27658_11_gram179_run box27658_11_gram179_left_eq box27658_11_gram179_right_eq box27658_11_gram180_checked box27658_11_gram181_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
