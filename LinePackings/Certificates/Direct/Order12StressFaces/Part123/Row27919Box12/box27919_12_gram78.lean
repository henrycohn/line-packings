module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box12.Bounds

/-! # Gram checks for row 27919 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27919_12_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram77_left.bind (run row27919Orientation.signs 2 0x85418173))).map Grid.toRows)
private def box27919_12_gram78_run0 : Option (Grid 12) := box27919_12_gram78_run0Rows.map Grid.ofRows
private theorem box27919_12_gram78_run0_eq : (box27919_12_gram77_left.bind (run row27919Orientation.signs 2 0x85418173)) = box27919_12_gram78_run0 := by decide +kernel

private theorem box27919_12_gram78_run : box27919_12_gram77_left.bind (run row27919Orientation.signs 2 0x85418173) = box27919_12_gram78_run0 :=
  box27919_12_gram78_run0_eq

private def box27919_12_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_12_gram78_run0 0 0 1 7 (-81929460027095) false).map Grid.toRows)
private def box27919_12_gram78_left : Option (Grid 12) := box27919_12_gram78_leftRows.map Grid.ofRows
private theorem box27919_12_gram78_left_eq : splitChild? row27919Orientation.signs box27919_12_gram78_run0 0 0 1 7 (-81929460027095) false = box27919_12_gram78_left := by decide +kernel

private def box27919_12_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_12_gram78_run0 0 0 1 7 (-81929460027095) true).map Grid.toRows)
private def box27919_12_gram78_right : Option (Grid 12) := box27919_12_gram78_rightRows.map Grid.ofRows
private theorem box27919_12_gram78_right_eq : splitChild? row27919Orientation.signs box27919_12_gram78_run0 0 0 1 7 (-81929460027095) true = box27919_12_gram78_right := by decide +kernel

private theorem box27919_12_gram79_run : box27919_12_gram78_left.bind (run row27919Orientation.signs 0 0x0) = box27919_12_gram78_left :=
  run_from_zero row27919Orientation.signs 0 box27919_12_gram78_left

private def box27919_12_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_12_gram78_left 0 0 3 7 (54844990060064) false).map Grid.toRows)
private def box27919_12_gram79_left : Option (Grid 12) := box27919_12_gram79_leftRows.map Grid.ofRows
private theorem box27919_12_gram79_left_eq : splitChild? row27919Orientation.signs box27919_12_gram78_left 0 0 3 7 (54844990060064) false = box27919_12_gram79_left := by decide +kernel

private def box27919_12_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_12_gram78_left 0 0 3 7 (54844990060064) true).map Grid.toRows)
private def box27919_12_gram79_right : Option (Grid 12) := box27919_12_gram79_rightRows.map Grid.ofRows
private theorem box27919_12_gram79_right_eq : splitChild? row27919Orientation.signs box27919_12_gram78_left 0 0 3 7 (54844990060064) true = box27919_12_gram79_right := by decide +kernel

private def box27919_12_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram79_left.bind (run row27919Orientation.signs 3 0x217332707031))).map Grid.toRows)
private def box27919_12_gram80_run0 : Option (Grid 12) := box27919_12_gram80_run0Rows.map Grid.ofRows
private theorem box27919_12_gram80_run0_eq : (box27919_12_gram79_left.bind (run row27919Orientation.signs 3 0x217332707031)) = box27919_12_gram80_run0 := by decide +kernel

private theorem box27919_12_gram80_run : box27919_12_gram79_left.bind (run row27919Orientation.signs 3 0x217332707031) = box27919_12_gram80_run0 :=
  box27919_12_gram80_run0_eq

private def box27919_12_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_12_gram80_run0 0 0 1 7 (-87463589881359) false).map Grid.toRows)
private def box27919_12_gram80_left : Option (Grid 12) := box27919_12_gram80_leftRows.map Grid.ofRows
private theorem box27919_12_gram80_left_eq : splitChild? row27919Orientation.signs box27919_12_gram80_run0 0 0 1 7 (-87463589881359) false = box27919_12_gram80_left := by decide +kernel

private def box27919_12_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_12_gram80_run0 0 0 1 7 (-87463589881359) true).map Grid.toRows)
private def box27919_12_gram80_right : Option (Grid 12) := box27919_12_gram80_rightRows.map Grid.ofRows
private theorem box27919_12_gram80_right_eq : splitChild? row27919Orientation.signs box27919_12_gram80_run0 0 0 1 7 (-87463589881359) true = box27919_12_gram80_right := by decide +kernel

private def box27919_12_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram80_left.bind (run row27919Orientation.signs 22 0xa274a754a593a753a543a3524231a395a57452732173a79153413270a1949173975394535471537143717031))).map Grid.toRows)
private def box27919_12_gram81_run0 : Option (Grid 12) := box27919_12_gram81_run0Rows.map Grid.ofRows
private theorem box27919_12_gram81_run0_eq : (box27919_12_gram80_left.bind (run row27919Orientation.signs 22 0xa274a754a593a753a543a3524231a395a57452732173a79153413270a1949173975394535471537143717031)) = box27919_12_gram81_run0 := by decide +kernel

private theorem box27919_12_gram81_run : box27919_12_gram80_left.bind (run row27919Orientation.signs 22 0xa274a754a593a753a543a3524231a395a57452732173a79153413270a1949173975394535471537143717031) = box27919_12_gram81_run0 :=
  box27919_12_gram81_run0_eq

def box27919_12_gram81 : Tree 12 := .close 22 0xa274a754a593a753a543a3524231a395a57452732173a79153413270a1949173975394535471537143717031
private theorem box27919_12_gram81_checked : box27919_12_gram81.checkToFrom row27919Orientation.signs (fun _ => false) box27919_12_gram80_left = true :=
  Tree.checkToFrom_close_eq box27919_12_gram81_run (by decide +kernel)

private def box27919_12_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram80_right.bind (run row27919Orientation.signs 23 0x732032a5a395a574a274a793a593a352a574a2745273a791534142313270a1949173975394535471537143717031))).map Grid.toRows)
private def box27919_12_gram82_run0 : Option (Grid 12) := box27919_12_gram82_run0Rows.map Grid.ofRows
private theorem box27919_12_gram82_run0_eq : (box27919_12_gram80_right.bind (run row27919Orientation.signs 23 0x732032a5a395a574a274a793a593a352a574a2745273a791534142313270a1949173975394535471537143717031)) = box27919_12_gram82_run0 := by decide +kernel

private theorem box27919_12_gram82_run : box27919_12_gram80_right.bind (run row27919Orientation.signs 23 0x732032a5a395a574a274a793a593a352a574a2745273a791534142313270a1949173975394535471537143717031) = box27919_12_gram82_run0 :=
  box27919_12_gram82_run0_eq

def box27919_12_gram82 : Tree 12 := .close 23 0x732032a5a395a574a274a793a593a352a574a2745273a791534142313270a1949173975394535471537143717031
private theorem box27919_12_gram82_checked : box27919_12_gram82.checkToFrom row27919Orientation.signs (fun _ => false) box27919_12_gram80_right = true :=
  Tree.checkToFrom_close_eq box27919_12_gram82_run (by decide +kernel)

def box27919_12_gram80 : Tree 12 := .split 3 0x217332707031 1 7 (-87463589881359) box27919_12_gram81 box27919_12_gram82
private theorem box27919_12_gram80_checked : box27919_12_gram80.checkToFrom row27919Orientation.signs (fun _ => false) box27919_12_gram79_left = true :=
  Tree.checkToFrom_split_eq box27919_12_gram80_run box27919_12_gram80_left_eq box27919_12_gram80_right_eq box27919_12_gram81_checked box27919_12_gram82_checked

private def box27919_12_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram79_right.bind (run row27919Orientation.signs 3 0x217332707031))).map Grid.toRows)
private def box27919_12_gram83_run0 : Option (Grid 12) := box27919_12_gram83_run0Rows.map Grid.ofRows
private theorem box27919_12_gram83_run0_eq : (box27919_12_gram79_right.bind (run row27919Orientation.signs 3 0x217332707031)) = box27919_12_gram83_run0 := by decide +kernel

private theorem box27919_12_gram83_run : box27919_12_gram79_right.bind (run row27919Orientation.signs 3 0x217332707031) = box27919_12_gram83_run0 :=
  box27919_12_gram83_run0_eq

private def box27919_12_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_12_gram83_run0 0 0 1 7 (-87463589881359) false).map Grid.toRows)
private def box27919_12_gram83_left : Option (Grid 12) := box27919_12_gram83_leftRows.map Grid.ofRows
private theorem box27919_12_gram83_left_eq : splitChild? row27919Orientation.signs box27919_12_gram83_run0 0 0 1 7 (-87463589881359) false = box27919_12_gram83_left := by decide +kernel

private def box27919_12_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_12_gram83_run0 0 0 1 7 (-87463589881359) true).map Grid.toRows)
private def box27919_12_gram83_right : Option (Grid 12) := box27919_12_gram83_rightRows.map Grid.ofRows
private theorem box27919_12_gram83_right_eq : splitChild? row27919Orientation.signs box27919_12_gram83_run0 0 0 1 7 (-87463589881359) true = box27919_12_gram83_right := by decide +kernel

private def box27919_12_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram83_left.bind (run row27919Orientation.signs 32 0x321021a992a532a5a395a574a174a754a793a593a543a352a391a295a574a274a174527397539253a791534142313270a19452739173975394535471537143717031))).map Grid.toRows)
private def box27919_12_gram84_run0 : Option (Grid 12) := box27919_12_gram84_run0Rows.map Grid.ofRows
private theorem box27919_12_gram84_run0_eq : (box27919_12_gram83_left.bind (run row27919Orientation.signs 32 0x321021a992a532a5a395a574a174a754a793a593a543a352a391a295a574a274a174527397539253a791534142313270a19452739173975394535471537143717031)) = box27919_12_gram84_run0 := by decide +kernel

private def box27919_12_gram84_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram84_run0.bind (run row27919Orientation.signs 1 0x3210))).map Grid.toRows)
private def box27919_12_gram84_run32 : Option (Grid 12) := box27919_12_gram84_run32Rows.map Grid.ofRows
private theorem box27919_12_gram84_run32_eq : (box27919_12_gram84_run0.bind (run row27919Orientation.signs 1 0x3210)) = box27919_12_gram84_run32 := by decide +kernel

private theorem box27919_12_gram84_run : box27919_12_gram83_left.bind (run row27919Orientation.signs 33 0x321021a992a532a5a395a574a174a754a793a593a543a352a391a295a574a274a174527397539253a791534142313270a19452739173975394535471537143717031) = box27919_12_gram84_run32 :=
  run_from_eq row27919Orientation.signs 32 1 0x321021a992a532a5a395a574a174a754a793a593a543a352a391a295a574a274a174527397539253a791534142313270a19452739173975394535471537143717031 box27919_12_gram84_run0_eq (box27919_12_gram84_run32_eq)

def box27919_12_gram84 : Tree 12 := .close 33 0x321021a992a532a5a395a574a174a754a793a593a543a352a391a295a574a274a174527397539253a791534142313270a19452739173975394535471537143717031
private theorem box27919_12_gram84_checked : box27919_12_gram84.checkToFrom row27919Orientation.signs (fun _ => false) box27919_12_gram83_left = true :=
  Tree.checkToFrom_close_eq box27919_12_gram84_run (by decide +kernel)

private def box27919_12_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram83_right.bind (run row27919Orientation.signs 32 0xa593a543a352a521213032a5a395a295a574a174a793a593a352a291a574a274a1745273217397539253a791534142313270a19452739173975394535471537143717031))).map Grid.toRows)
private def box27919_12_gram85_run0 : Option (Grid 12) := box27919_12_gram85_run0Rows.map Grid.ofRows
private theorem box27919_12_gram85_run0_eq : (box27919_12_gram83_right.bind (run row27919Orientation.signs 32 0xa593a543a352a521213032a5a395a295a574a174a793a593a352a291a574a274a1745273217397539253a791534142313270a19452739173975394535471537143717031)) = box27919_12_gram85_run0 := by decide +kernel

private def box27919_12_gram85_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram85_run0.bind (run row27919Orientation.signs 2 0xa593a543))).map Grid.toRows)
private def box27919_12_gram85_run32 : Option (Grid 12) := box27919_12_gram85_run32Rows.map Grid.ofRows
private theorem box27919_12_gram85_run32_eq : (box27919_12_gram85_run0.bind (run row27919Orientation.signs 2 0xa593a543)) = box27919_12_gram85_run32 := by decide +kernel

private theorem box27919_12_gram85_run : box27919_12_gram83_right.bind (run row27919Orientation.signs 34 0xa593a543a352a521213032a5a395a295a574a174a793a593a352a291a574a274a1745273217397539253a791534142313270a19452739173975394535471537143717031) = box27919_12_gram85_run32 :=
  run_from_eq row27919Orientation.signs 32 2 0xa593a543a352a521213032a5a395a295a574a174a793a593a352a291a574a274a1745273217397539253a791534142313270a19452739173975394535471537143717031 box27919_12_gram85_run0_eq (box27919_12_gram85_run32_eq)

def box27919_12_gram85 : Tree 12 := .close 34 0xa593a543a352a521213032a5a395a295a574a174a793a593a352a291a574a274a1745273217397539253a791534142313270a19452739173975394535471537143717031
private theorem box27919_12_gram85_checked : box27919_12_gram85.checkToFrom row27919Orientation.signs (fun _ => false) box27919_12_gram83_right = true :=
  Tree.checkToFrom_close_eq box27919_12_gram85_run (by decide +kernel)

def box27919_12_gram83 : Tree 12 := .split 3 0x217332707031 1 7 (-87463589881359) box27919_12_gram84 box27919_12_gram85
private theorem box27919_12_gram83_checked : box27919_12_gram83.checkToFrom row27919Orientation.signs (fun _ => false) box27919_12_gram79_right = true :=
  Tree.checkToFrom_split_eq box27919_12_gram83_run box27919_12_gram83_left_eq box27919_12_gram83_right_eq box27919_12_gram84_checked box27919_12_gram85_checked

def box27919_12_gram79 : Tree 12 := .split 0 0x0 3 7 (54844990060064) box27919_12_gram80 box27919_12_gram83
private theorem box27919_12_gram79_checked : box27919_12_gram79.checkToFrom row27919Orientation.signs (fun _ => false) box27919_12_gram78_left = true :=
  Tree.checkToFrom_split_eq box27919_12_gram79_run box27919_12_gram79_left_eq box27919_12_gram79_right_eq box27919_12_gram80_checked box27919_12_gram83_checked

private def box27919_12_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram78_right.bind (run row27919Orientation.signs 2 0x53717031))).map Grid.toRows)
private def box27919_12_gram86_run0 : Option (Grid 12) := box27919_12_gram86_run0Rows.map Grid.ofRows
private theorem box27919_12_gram86_run0_eq : (box27919_12_gram78_right.bind (run row27919Orientation.signs 2 0x53717031)) = box27919_12_gram86_run0 := by decide +kernel

private theorem box27919_12_gram86_run : box27919_12_gram78_right.bind (run row27919Orientation.signs 2 0x53717031) = box27919_12_gram86_run0 :=
  box27919_12_gram86_run0_eq

private def box27919_12_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_12_gram86_run0 0 0 3 7 (54844990060064) false).map Grid.toRows)
private def box27919_12_gram86_left : Option (Grid 12) := box27919_12_gram86_leftRows.map Grid.ofRows
private theorem box27919_12_gram86_left_eq : splitChild? row27919Orientation.signs box27919_12_gram86_run0 0 0 3 7 (54844990060064) false = box27919_12_gram86_left := by decide +kernel

private def box27919_12_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_12_gram86_run0 0 0 3 7 (54844990060064) true).map Grid.toRows)
private def box27919_12_gram86_right : Option (Grid 12) := box27919_12_gram86_rightRows.map Grid.ofRows
private theorem box27919_12_gram86_right_eq : splitChild? row27919Orientation.signs box27919_12_gram86_run0 0 0 3 7 (54844990060064) true = box27919_12_gram86_right := by decide +kernel

private def box27919_12_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram86_left.bind (run row27919Orientation.signs 32 0x63977632639776326397763263b99673763263b9b3759681b387b785618485739173985397537653637261528471534132708573817376536372437170313270))).map Grid.toRows)
private def box27919_12_gram87_run0 : Option (Grid 12) := box27919_12_gram87_run0Rows.map Grid.ofRows
private theorem box27919_12_gram87_run0_eq : (box27919_12_gram86_left.bind (run row27919Orientation.signs 32 0x63977632639776326397763263b99673763263b9b3759681b387b785618485739173985397537653637261528471534132708573817376536372437170313270)) = box27919_12_gram87_run0 := by decide +kernel

private theorem box27919_12_gram87_run : box27919_12_gram86_left.bind (run row27919Orientation.signs 32 0x63977632639776326397763263b99673763263b9b3759681b387b785618485739173985397537653637261528471534132708573817376536372437170313270) = box27919_12_gram87_run0 :=
  box27919_12_gram87_run0_eq

private def box27919_12_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_12_gram87_run0 0 0 1 7 (-76395330172831) false).map Grid.toRows)
private def box27919_12_gram87_left : Option (Grid 12) := box27919_12_gram87_leftRows.map Grid.ofRows
private theorem box27919_12_gram87_left_eq : splitChild? row27919Orientation.signs box27919_12_gram87_run0 0 0 1 7 (-76395330172831) false = box27919_12_gram87_left := by decide +kernel

private def box27919_12_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_12_gram87_run0 0 0 1 7 (-76395330172831) true).map Grid.toRows)
private def box27919_12_gram87_right : Option (Grid 12) := box27919_12_gram87_rightRows.map Grid.ofRows
private theorem box27919_12_gram87_right_eq : splitChild? row27919Orientation.signs box27919_12_gram87_run0 0 0 1 7 (-76395330172831) true = box27919_12_gram87_right := by decide +kernel

private def box27919_12_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram87_left.bind (run row27919Orientation.signs 32 0x207552a450a4a574a274a074a764a754a793a593a062a3527632423160b963a932a5a395a295b084a574a764a793a592a3527632a2916481639792a6a276b475a574a174a7649083987396735273617321735073975392537632a7916481847153414031637032706397a1945273917381736173807397539453607276325471537143717031))).map Grid.toRows)
private def box27919_12_gram88_run0 : Option (Grid 12) := box27919_12_gram88_run0Rows.map Grid.ofRows
private theorem box27919_12_gram88_run0_eq : (box27919_12_gram87_left.bind (run row27919Orientation.signs 32 0x207552a450a4a574a274a074a764a754a793a593a062a3527632423160b963a932a5a395a295b084a574a764a793a592a3527632a2916481639792a6a276b475a574a174a7649083987396735273617321735073975392537632a7916481847153414031637032706397a1945273917381736173807397539453607276325471537143717031)) = box27919_12_gram88_run0 := by decide +kernel

private def box27919_12_gram88_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram88_run0.bind (run row27919Orientation.signs 32 0x207552a450a4a574a274a074a764a754a793a593a062a3527632423160b963a932a5a395a295b084a574a764a793a592a3527632a2916481639792a6a276b475a574a174a764))).map Grid.toRows)
private def box27919_12_gram88_run32 : Option (Grid 12) := box27919_12_gram88_run32Rows.map Grid.ofRows
private theorem box27919_12_gram88_run32_eq : (box27919_12_gram88_run0.bind (run row27919Orientation.signs 32 0x207552a450a4a574a274a074a764a754a793a593a062a3527632423160b963a932a5a395a295b084a574a764a793a592a3527632a2916481639792a6a276b475a574a174a764)) = box27919_12_gram88_run32 := by decide +kernel

private def box27919_12_gram88_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram88_run32.bind (run row27919Orientation.signs 3 0x207552a450a4))).map Grid.toRows)
private def box27919_12_gram88_run64 : Option (Grid 12) := box27919_12_gram88_run64Rows.map Grid.ofRows
private theorem box27919_12_gram88_run64_eq : (box27919_12_gram88_run32.bind (run row27919Orientation.signs 3 0x207552a450a4)) = box27919_12_gram88_run64 := by decide +kernel

private theorem box27919_12_gram88_run : box27919_12_gram87_left.bind (run row27919Orientation.signs 67 0x207552a450a4a574a274a074a764a754a793a593a062a3527632423160b963a932a5a395a295b084a574a764a793a592a3527632a2916481639792a6a276b475a574a174a7649083987396735273617321735073975392537632a7916481847153414031637032706397a1945273917381736173807397539453607276325471537143717031) = box27919_12_gram88_run64 :=
  run_from_eq row27919Orientation.signs 32 35 0x207552a450a4a574a274a074a764a754a793a593a062a3527632423160b963a932a5a395a295b084a574a764a793a592a3527632a2916481639792a6a276b475a574a174a7649083987396735273617321735073975392537632a7916481847153414031637032706397a1945273917381736173807397539453607276325471537143717031 box27919_12_gram88_run0_eq (run_from_eq row27919Orientation.signs 32 3 0x207552a450a4a574a274a074a764a754a793a593a062a3527632423160b963a932a5a395a295b084a574a764a793a592a3527632a2916481639792a6a276b475a574a174a764 box27919_12_gram88_run32_eq (box27919_12_gram88_run64_eq))

def box27919_12_gram88 : Tree 12 := .close 67 0x207552a450a4a574a274a074a764a754a793a593a062a3527632423160b963a932a5a395a295b084a574a764a793a592a3527632a2916481639792a6a276b475a574a174a7649083987396735273617321735073975392537632a7916481847153414031637032706397a1945273917381736173807397539453607276325471537143717031
private theorem box27919_12_gram88_checked : box27919_12_gram88.checkToFrom row27919Orientation.signs (fun _ => false) box27919_12_gram87_left = true :=
  Tree.checkToFrom_close_eq box27919_12_gram88_run (by decide +kernel)

private def box27919_12_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram87_right.bind (run row27919Orientation.signs 32 0x732032a5a395a295a574a764a793a592a35297327632a2916471639792a6a276a194a57496735273617321739753945392537632a791534163703270a19452739173945360725471537143717031))).map Grid.toRows)
private def box27919_12_gram89_run0 : Option (Grid 12) := box27919_12_gram89_run0Rows.map Grid.ofRows
private theorem box27919_12_gram89_run0_eq : (box27919_12_gram87_right.bind (run row27919Orientation.signs 32 0x732032a5a395a295a574a764a793a592a35297327632a2916471639792a6a276a194a57496735273617321739753945392537632a791534163703270a19452739173945360725471537143717031)) = box27919_12_gram89_run0 := by decide +kernel

private def box27919_12_gram89_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram89_run0.bind (run row27919Orientation.signs 7 0x732032a5a395a295a574a764a793))).map Grid.toRows)
private def box27919_12_gram89_run32 : Option (Grid 12) := box27919_12_gram89_run32Rows.map Grid.ofRows
private theorem box27919_12_gram89_run32_eq : (box27919_12_gram89_run0.bind (run row27919Orientation.signs 7 0x732032a5a395a295a574a764a793)) = box27919_12_gram89_run32 := by decide +kernel

private theorem box27919_12_gram89_run : box27919_12_gram87_right.bind (run row27919Orientation.signs 39 0x732032a5a395a295a574a764a793a592a35297327632a2916471639792a6a276a194a57496735273617321739753945392537632a791534163703270a19452739173945360725471537143717031) = box27919_12_gram89_run32 :=
  run_from_eq row27919Orientation.signs 32 7 0x732032a5a395a295a574a764a793a592a35297327632a2916471639792a6a276a194a57496735273617321739753945392537632a791534163703270a19452739173945360725471537143717031 box27919_12_gram89_run0_eq (box27919_12_gram89_run32_eq)

def box27919_12_gram89 : Tree 12 := .close 39 0x732032a5a395a295a574a764a793a592a35297327632a2916471639792a6a276a194a57496735273617321739753945392537632a791534163703270a19452739173945360725471537143717031
private theorem box27919_12_gram89_checked : box27919_12_gram89.checkToFrom row27919Orientation.signs (fun _ => false) box27919_12_gram87_right = true :=
  Tree.checkToFrom_close_eq box27919_12_gram89_run (by decide +kernel)

def box27919_12_gram87 : Tree 12 := .split 32 0x63977632639776326397763263b99673763263b9b3759681b387b785618485739173985397537653637261528471534132708573817376536372437170313270 1 7 (-76395330172831) box27919_12_gram88 box27919_12_gram89
private theorem box27919_12_gram87_checked : box27919_12_gram87.checkToFrom row27919Orientation.signs (fun _ => false) box27919_12_gram86_left = true :=
  Tree.checkToFrom_split_eq box27919_12_gram87_run box27919_12_gram87_left_eq box27919_12_gram87_right_eq box27919_12_gram88_checked box27919_12_gram89_checked

private def box27919_12_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram86_right.bind (run row27919Orientation.signs 17 0x9681b3756152b7856184857398715341423140319173817321739753637243713270))).map Grid.toRows)
private def box27919_12_gram90_run0 : Option (Grid 12) := box27919_12_gram90_run0Rows.map Grid.ofRows
private theorem box27919_12_gram90_run0_eq : (box27919_12_gram86_right.bind (run row27919Orientation.signs 17 0x9681b3756152b7856184857398715341423140319173817321739753637243713270)) = box27919_12_gram90_run0 := by decide +kernel

private theorem box27919_12_gram90_run : box27919_12_gram86_right.bind (run row27919Orientation.signs 17 0x9681b3756152b7856184857398715341423140319173817321739753637243713270) = box27919_12_gram90_run0 :=
  box27919_12_gram90_run0_eq

private def box27919_12_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_12_gram90_run0 0 0 1 7 (-76395330172831) false).map Grid.toRows)
private def box27919_12_gram90_left : Option (Grid 12) := box27919_12_gram90_leftRows.map Grid.ofRows
private theorem box27919_12_gram90_left_eq : splitChild? row27919Orientation.signs box27919_12_gram90_run0 0 0 1 7 (-76395330172831) false = box27919_12_gram90_left := by decide +kernel

private def box27919_12_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_12_gram90_run0 0 0 1 7 (-76395330172831) true).map Grid.toRows)
private def box27919_12_gram90_right : Option (Grid 12) := box27919_12_gram90_rightRows.map Grid.ofRows
private theorem box27919_12_gram90_right_eq : splitChild? row27919Orientation.signs box27919_12_gram90_run0 0 0 1 7 (-76395330172831) true = box27919_12_gram90_right := by decide +kernel

private def box27919_12_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram90_left.bind (run row27919Orientation.signs 32 0x40a3a372a072a791a291a721a740213092a532a5a395a295a095a574a174a793a5939173a192a062a352972092a6a295a574a274a7939673a3527632639792a6a2539253a543a352763296706370427063b960b9b084a574967352732173507360727632a791847153414031327063b9b387b785b475a1949083987385739173807397539453637276815471537143717031))).map Grid.toRows)
private def box27919_12_gram91_run0 : Option (Grid 12) := box27919_12_gram91_run0Rows.map Grid.ofRows
private theorem box27919_12_gram91_run0_eq : (box27919_12_gram90_left.bind (run row27919Orientation.signs 32 0x40a3a372a072a791a291a721a740213092a532a5a395a295a095a574a174a793a5939173a192a062a352972092a6a295a574a274a7939673a3527632639792a6a2539253a543a352763296706370427063b960b9b084a574967352732173507360727632a791847153414031327063b9b387b785b475a1949083987385739173807397539453637276815471537143717031)) = box27919_12_gram91_run0 := by decide +kernel

private def box27919_12_gram91_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram91_run0.bind (run row27919Orientation.signs 32 0x40a3a372a072a791a291a721a740213092a532a5a395a295a095a574a174a793a5939173a192a062a352972092a6a295a574a274a7939673a3527632639792a6a2539253a543a352763296706370427063b9))).map Grid.toRows)
private def box27919_12_gram91_run32 : Option (Grid 12) := box27919_12_gram91_run32Rows.map Grid.ofRows
private theorem box27919_12_gram91_run32_eq : (box27919_12_gram91_run0.bind (run row27919Orientation.signs 32 0x40a3a372a072a791a291a721a740213092a532a5a395a295a095a574a174a793a5939173a192a062a352972092a6a295a574a274a7939673a3527632639792a6a2539253a543a352763296706370427063b9)) = box27919_12_gram91_run32 := by decide +kernel

private def box27919_12_gram91_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram91_run32.bind (run row27919Orientation.signs 9 0x40a3a372a072a791a291a721a740213092a5))).map Grid.toRows)
private def box27919_12_gram91_run64 : Option (Grid 12) := box27919_12_gram91_run64Rows.map Grid.ofRows
private theorem box27919_12_gram91_run64_eq : (box27919_12_gram91_run32.bind (run row27919Orientation.signs 9 0x40a3a372a072a791a291a721a740213092a5)) = box27919_12_gram91_run64 := by decide +kernel

private theorem box27919_12_gram91_run : box27919_12_gram90_left.bind (run row27919Orientation.signs 73 0x40a3a372a072a791a291a721a740213092a532a5a395a295a095a574a174a793a5939173a192a062a352972092a6a295a574a274a7939673a3527632639792a6a2539253a543a352763296706370427063b960b9b084a574967352732173507360727632a791847153414031327063b9b387b785b475a1949083987385739173807397539453637276815471537143717031) = box27919_12_gram91_run64 :=
  run_from_eq row27919Orientation.signs 32 41 0x40a3a372a072a791a291a721a740213092a532a5a395a295a095a574a174a793a5939173a192a062a352972092a6a295a574a274a7939673a3527632639792a6a2539253a543a352763296706370427063b960b9b084a574967352732173507360727632a791847153414031327063b9b387b785b475a1949083987385739173807397539453637276815471537143717031 box27919_12_gram91_run0_eq (run_from_eq row27919Orientation.signs 32 9 0x40a3a372a072a791a291a721a740213092a532a5a395a295a095a574a174a793a5939173a192a062a352972092a6a295a574a274a7939673a3527632639792a6a2539253a543a352763296706370427063b9 box27919_12_gram91_run32_eq (box27919_12_gram91_run64_eq))

def box27919_12_gram91 : Tree 12 := .close 73 0x40a3a372a072a791a291a721a740213092a532a5a395a295a095a574a174a793a5939173a192a062a352972092a6a295a574a274a7939673a3527632639792a6a2539253a543a352763296706370427063b960b9b084a574967352732173507360727632a791847153414031327063b9b387b785b475a1949083987385739173807397539453637276815471537143717031
private theorem box27919_12_gram91_checked : box27919_12_gram91.checkToFrom row27919Orientation.signs (fun _ => false) box27919_12_gram90_left = true :=
  Tree.checkToFrom_close_eq box27919_12_gram91_run (by decide +kernel)

private def box27919_12_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram90_right.bind (run row27919Orientation.signs 32 0x20a5a09550a4a574a274a754a5935273a753a543a043a062a352423160b932a5a395a295b084a574a274a793a5939253a3525031967092b6b475a574a274b27352732173975360527632a791b78176818471534140314270327063b9b387b175a194908391738173807350739753945360725471537143717031))).map Grid.toRows)
private def box27919_12_gram92_run0 : Option (Grid 12) := box27919_12_gram92_run0Rows.map Grid.ofRows
private theorem box27919_12_gram92_run0_eq : (box27919_12_gram90_right.bind (run row27919Orientation.signs 32 0x20a5a09550a4a574a274a754a5935273a753a543a043a062a352423160b932a5a395a295b084a574a274a793a5939253a3525031967092b6b475a574a274b27352732173975360527632a791b78176818471534140314270327063b9b387b175a194908391738173807350739753945360725471537143717031)) = box27919_12_gram92_run0 := by decide +kernel

private def box27919_12_gram92_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram92_run0.bind (run row27919Orientation.signs 29 0x20a5a09550a4a574a274a754a5935273a753a543a043a062a352423160b932a5a395a295b084a574a274a793a5939253a3525031967092b6b475))).map Grid.toRows)
private def box27919_12_gram92_run32 : Option (Grid 12) := box27919_12_gram92_run32Rows.map Grid.ofRows
private theorem box27919_12_gram92_run32_eq : (box27919_12_gram92_run0.bind (run row27919Orientation.signs 29 0x20a5a09550a4a574a274a754a5935273a753a543a043a062a352423160b932a5a395a295b084a574a274a793a5939253a3525031967092b6b475)) = box27919_12_gram92_run32 := by decide +kernel

private theorem box27919_12_gram92_run : box27919_12_gram90_right.bind (run row27919Orientation.signs 61 0x20a5a09550a4a574a274a754a5935273a753a543a043a062a352423160b932a5a395a295b084a574a274a793a5939253a3525031967092b6b475a574a274b27352732173975360527632a791b78176818471534140314270327063b9b387b175a194908391738173807350739753945360725471537143717031) = box27919_12_gram92_run32 :=
  run_from_eq row27919Orientation.signs 32 29 0x20a5a09550a4a574a274a754a5935273a753a543a043a062a352423160b932a5a395a295b084a574a274a793a5939253a3525031967092b6b475a574a274b27352732173975360527632a791b78176818471534140314270327063b9b387b175a194908391738173807350739753945360725471537143717031 box27919_12_gram92_run0_eq (box27919_12_gram92_run32_eq)

def box27919_12_gram92 : Tree 12 := .close 61 0x20a5a09550a4a574a274a754a5935273a753a543a043a062a352423160b932a5a395a295b084a574a274a793a5939253a3525031967092b6b475a574a274b27352732173975360527632a791b78176818471534140314270327063b9b387b175a194908391738173807350739753945360725471537143717031
private theorem box27919_12_gram92_checked : box27919_12_gram92.checkToFrom row27919Orientation.signs (fun _ => false) box27919_12_gram90_right = true :=
  Tree.checkToFrom_close_eq box27919_12_gram92_run (by decide +kernel)

def box27919_12_gram90 : Tree 12 := .split 17 0x9681b3756152b7856184857398715341423140319173817321739753637243713270 1 7 (-76395330172831) box27919_12_gram91 box27919_12_gram92
private theorem box27919_12_gram90_checked : box27919_12_gram90.checkToFrom row27919Orientation.signs (fun _ => false) box27919_12_gram86_right = true :=
  Tree.checkToFrom_split_eq box27919_12_gram90_run box27919_12_gram90_left_eq box27919_12_gram90_right_eq box27919_12_gram91_checked box27919_12_gram92_checked

def box27919_12_gram86 : Tree 12 := .split 2 0x53717031 3 7 (54844990060064) box27919_12_gram87 box27919_12_gram90
private theorem box27919_12_gram86_checked : box27919_12_gram86.checkToFrom row27919Orientation.signs (fun _ => false) box27919_12_gram78_right = true :=
  Tree.checkToFrom_split_eq box27919_12_gram86_run box27919_12_gram86_left_eq box27919_12_gram86_right_eq box27919_12_gram87_checked box27919_12_gram90_checked

def box27919_12_gram78 : Tree 12 := .split 2 0x85418173 1 7 (-81929460027095) box27919_12_gram79 box27919_12_gram86
theorem box27919_12_gram78_checked : box27919_12_gram78.checkToFrom row27919Orientation.signs (fun _ => false) box27919_12_gram77_left = true :=
  Tree.checkToFrom_split_eq box27919_12_gram78_run box27919_12_gram78_left_eq box27919_12_gram78_right_eq box27919_12_gram79_checked box27919_12_gram86_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
