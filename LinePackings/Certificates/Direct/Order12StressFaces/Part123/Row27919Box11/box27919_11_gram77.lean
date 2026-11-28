module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box11.Bounds

/-! # Gram checks for row 27919 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27919_11_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram53_right.bind (run row27919Orientation.signs 3 0x854143755471))).map Grid.toRows)
private def box27919_11_gram77_run0 : Option (Grid 12) := box27919_11_gram77_run0Rows.map Grid.ofRows
private theorem box27919_11_gram77_run0_eq : (box27919_11_gram53_right.bind (run row27919Orientation.signs 3 0x854143755471)) = box27919_11_gram77_run0 := by decide +kernel

private theorem box27919_11_gram77_run : box27919_11_gram53_right.bind (run row27919Orientation.signs 3 0x854143755471) = box27919_11_gram77_run0 :=
  box27919_11_gram77_run0_eq

private def box27919_11_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_11_gram77_run0 0 0 3 7 (59701188464666) false).map Grid.toRows)
private def box27919_11_gram77_left : Option (Grid 12) := box27919_11_gram77_leftRows.map Grid.ofRows
private theorem box27919_11_gram77_left_eq : splitChild? row27919Orientation.signs box27919_11_gram77_run0 0 0 3 7 (59701188464666) false = box27919_11_gram77_left := by decide +kernel

private def box27919_11_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_11_gram77_run0 0 0 3 7 (59701188464666) true).map Grid.toRows)
private def box27919_11_gram77_right : Option (Grid 12) := box27919_11_gram77_rightRows.map Grid.ofRows
private theorem box27919_11_gram77_right_eq : splitChild? row27919Orientation.signs box27919_11_gram77_run0 0 0 3 7 (59701188464666) true = box27919_11_gram77_right := by decide +kernel

private def box27919_11_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram77_left.bind (run row27919Orientation.signs 2 0x85418173))).map Grid.toRows)
private def box27919_11_gram78_run0 : Option (Grid 12) := box27919_11_gram78_run0Rows.map Grid.ofRows
private theorem box27919_11_gram78_run0_eq : (box27919_11_gram77_left.bind (run row27919Orientation.signs 2 0x85418173)) = box27919_11_gram78_run0 := by decide +kernel

private theorem box27919_11_gram78_run : box27919_11_gram77_left.bind (run row27919Orientation.signs 2 0x85418173) = box27919_11_gram78_run0 :=
  box27919_11_gram78_run0_eq

private def box27919_11_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_11_gram78_run0 0 0 1 7 (-81468816110441) false).map Grid.toRows)
private def box27919_11_gram78_left : Option (Grid 12) := box27919_11_gram78_leftRows.map Grid.ofRows
private theorem box27919_11_gram78_left_eq : splitChild? row27919Orientation.signs box27919_11_gram78_run0 0 0 1 7 (-81468816110441) false = box27919_11_gram78_left := by decide +kernel

private def box27919_11_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_11_gram78_run0 0 0 1 7 (-81468816110441) true).map Grid.toRows)
private def box27919_11_gram78_right : Option (Grid 12) := box27919_11_gram78_rightRows.map Grid.ofRows
private theorem box27919_11_gram78_right_eq : splitChild? row27919Orientation.signs box27919_11_gram78_run0 0 0 1 7 (-81468816110441) true = box27919_11_gram78_right := by decide +kernel

private theorem box27919_11_gram79_run : box27919_11_gram78_left.bind (run row27919Orientation.signs 0 0x0) = box27919_11_gram78_left :=
  run_from_zero row27919Orientation.signs 0 box27919_11_gram78_left

private def box27919_11_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_11_gram78_left 0 0 3 7 (54000318788071) false).map Grid.toRows)
private def box27919_11_gram79_left : Option (Grid 12) := box27919_11_gram79_leftRows.map Grid.ofRows
private theorem box27919_11_gram79_left_eq : splitChild? row27919Orientation.signs box27919_11_gram78_left 0 0 3 7 (54000318788071) false = box27919_11_gram79_left := by decide +kernel

private def box27919_11_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_11_gram78_left 0 0 3 7 (54000318788071) true).map Grid.toRows)
private def box27919_11_gram79_right : Option (Grid 12) := box27919_11_gram79_rightRows.map Grid.ofRows
private theorem box27919_11_gram79_right_eq : splitChild? row27919Orientation.signs box27919_11_gram78_left 0 0 3 7 (54000318788071) true = box27919_11_gram79_right := by decide +kernel

private def box27919_11_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram79_left.bind (run row27919Orientation.signs 3 0x217332707031))).map Grid.toRows)
private def box27919_11_gram80_run0 : Option (Grid 12) := box27919_11_gram80_run0Rows.map Grid.ofRows
private theorem box27919_11_gram80_run0_eq : (box27919_11_gram79_left.bind (run row27919Orientation.signs 3 0x217332707031)) = box27919_11_gram80_run0 := by decide +kernel

private theorem box27919_11_gram80_run : box27919_11_gram79_left.bind (run row27919Orientation.signs 3 0x217332707031) = box27919_11_gram80_run0 :=
  box27919_11_gram80_run0_eq

private def box27919_11_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_11_gram80_run0 0 0 1 7 (-87066100680975) false).map Grid.toRows)
private def box27919_11_gram80_left : Option (Grid 12) := box27919_11_gram80_leftRows.map Grid.ofRows
private theorem box27919_11_gram80_left_eq : splitChild? row27919Orientation.signs box27919_11_gram80_run0 0 0 1 7 (-87066100680975) false = box27919_11_gram80_left := by decide +kernel

private def box27919_11_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_11_gram80_run0 0 0 1 7 (-87066100680975) true).map Grid.toRows)
private def box27919_11_gram80_right : Option (Grid 12) := box27919_11_gram80_rightRows.map Grid.ofRows
private theorem box27919_11_gram80_right_eq : splitChild? row27919Orientation.signs box27919_11_gram80_run0 0 0 1 7 (-87066100680975) true = box27919_11_gram80_right := by decide +kernel

private def box27919_11_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram80_left.bind (run row27919Orientation.signs 26 0x53a2a592a291213092a532a5a395a295a574a274a1749253a791534142313270a194527391739753945354715371437132717031))).map Grid.toRows)
private def box27919_11_gram81_run0 : Option (Grid 12) := box27919_11_gram81_run0Rows.map Grid.ofRows
private theorem box27919_11_gram81_run0_eq : (box27919_11_gram80_left.bind (run row27919Orientation.signs 26 0x53a2a592a291213092a532a5a395a295a574a274a1749253a791534142313270a194527391739753945354715371437132717031)) = box27919_11_gram81_run0 := by decide +kernel

private theorem box27919_11_gram81_run : box27919_11_gram80_left.bind (run row27919Orientation.signs 26 0x53a2a592a291213092a532a5a395a295a574a274a1749253a791534142313270a194527391739753945354715371437132717031) = box27919_11_gram81_run0 :=
  box27919_11_gram81_run0_eq

def box27919_11_gram81 : Tree 12 := .close 26 0x53a2a592a291213092a532a5a395a295a574a274a1749253a791534142313270a194527391739753945354715371437132717031
private theorem box27919_11_gram81_checked : box27919_11_gram81.checkToFrom row27919Orientation.signs (fun _ => false) box27919_11_gram80_left = true :=
  Tree.checkToFrom_close_eq box27919_11_gram81_run (by decide +kernel)

private def box27919_11_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram80_right.bind (run row27919Orientation.signs 22 0xa354a593a352a395a295a574a27452739253a791534142313270a19452739173975394535471537143717031))).map Grid.toRows)
private def box27919_11_gram82_run0 : Option (Grid 12) := box27919_11_gram82_run0Rows.map Grid.ofRows
private theorem box27919_11_gram82_run0_eq : (box27919_11_gram80_right.bind (run row27919Orientation.signs 22 0xa354a593a352a395a295a574a27452739253a791534142313270a19452739173975394535471537143717031)) = box27919_11_gram82_run0 := by decide +kernel

private theorem box27919_11_gram82_run : box27919_11_gram80_right.bind (run row27919Orientation.signs 22 0xa354a593a352a395a295a574a27452739253a791534142313270a19452739173975394535471537143717031) = box27919_11_gram82_run0 :=
  box27919_11_gram82_run0_eq

def box27919_11_gram82 : Tree 12 := .close 22 0xa354a593a352a395a295a574a27452739253a791534142313270a19452739173975394535471537143717031
private theorem box27919_11_gram82_checked : box27919_11_gram82.checkToFrom row27919Orientation.signs (fun _ => false) box27919_11_gram80_right = true :=
  Tree.checkToFrom_close_eq box27919_11_gram82_run (by decide +kernel)

def box27919_11_gram80 : Tree 12 := .split 3 0x217332707031 1 7 (-87066100680975) box27919_11_gram81 box27919_11_gram82
private theorem box27919_11_gram80_checked : box27919_11_gram80.checkToFrom row27919Orientation.signs (fun _ => false) box27919_11_gram79_left = true :=
  Tree.checkToFrom_split_eq box27919_11_gram80_run box27919_11_gram80_left_eq box27919_11_gram80_right_eq box27919_11_gram81_checked box27919_11_gram82_checked

private def box27919_11_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram79_right.bind (run row27919Orientation.signs 4 0x8273217332707031))).map Grid.toRows)
private def box27919_11_gram83_run0 : Option (Grid 12) := box27919_11_gram83_run0Rows.map Grid.ofRows
private theorem box27919_11_gram83_run0_eq : (box27919_11_gram79_right.bind (run row27919Orientation.signs 4 0x8273217332707031)) = box27919_11_gram83_run0 := by decide +kernel

private theorem box27919_11_gram83_run : box27919_11_gram79_right.bind (run row27919Orientation.signs 4 0x8273217332707031) = box27919_11_gram83_run0 :=
  box27919_11_gram83_run0_eq

private def box27919_11_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_11_gram83_run0 0 0 1 7 (-87066100680975) false).map Grid.toRows)
private def box27919_11_gram83_left : Option (Grid 12) := box27919_11_gram83_leftRows.map Grid.ofRows
private theorem box27919_11_gram83_left_eq : splitChild? row27919Orientation.signs box27919_11_gram83_run0 0 0 1 7 (-87066100680975) false = box27919_11_gram83_left := by decide +kernel

private def box27919_11_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_11_gram83_run0 0 0 1 7 (-87066100680975) true).map Grid.toRows)
private def box27919_11_gram83_right : Option (Grid 12) := box27919_11_gram83_rightRows.map Grid.ofRows
private theorem box27919_11_gram83_right_eq : splitChild? row27919Orientation.signs box27919_11_gram83_run0 0 0 1 7 (-87066100680975) true = box27919_11_gram83_right := by decide +kernel

private def box27919_11_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram83_left.bind (run row27919Orientation.signs 18 0xa354a593a352a395a574a79153413270a194527391739753945354715371437132717031))).map Grid.toRows)
private def box27919_11_gram84_run0 : Option (Grid 12) := box27919_11_gram84_run0Rows.map Grid.ofRows
private theorem box27919_11_gram84_run0_eq : (box27919_11_gram83_left.bind (run row27919Orientation.signs 18 0xa354a593a352a395a574a79153413270a194527391739753945354715371437132717031)) = box27919_11_gram84_run0 := by decide +kernel

private theorem box27919_11_gram84_run : box27919_11_gram83_left.bind (run row27919Orientation.signs 18 0xa354a593a352a395a574a79153413270a194527391739753945354715371437132717031) = box27919_11_gram84_run0 :=
  box27919_11_gram84_run0_eq

def box27919_11_gram84 : Tree 12 := .close 18 0xa354a593a352a395a574a79153413270a194527391739753945354715371437132717031
private theorem box27919_11_gram84_checked : box27919_11_gram84.checkToFrom row27919Orientation.signs (fun _ => false) box27919_11_gram83_left = true :=
  Tree.checkToFrom_close_eq box27919_11_gram84_run (by decide +kernel)

private def box27919_11_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram83_right.bind (run row27919Orientation.signs 30 0x52a4a574a274a754a793a593a3524270a295a574a27452739253a791534142314031327092b6b285a194857352739173975394535471537143717031))).map Grid.toRows)
private def box27919_11_gram85_run0 : Option (Grid 12) := box27919_11_gram85_run0Rows.map Grid.ofRows
private theorem box27919_11_gram85_run0_eq : (box27919_11_gram83_right.bind (run row27919Orientation.signs 30 0x52a4a574a274a754a793a593a3524270a295a574a27452739253a791534142314031327092b6b285a194857352739173975394535471537143717031)) = box27919_11_gram85_run0 := by decide +kernel

private theorem box27919_11_gram85_run : box27919_11_gram83_right.bind (run row27919Orientation.signs 30 0x52a4a574a274a754a793a593a3524270a295a574a27452739253a791534142314031327092b6b285a194857352739173975394535471537143717031) = box27919_11_gram85_run0 :=
  box27919_11_gram85_run0_eq

def box27919_11_gram85 : Tree 12 := .close 30 0x52a4a574a274a754a793a593a3524270a295a574a27452739253a791534142314031327092b6b285a194857352739173975394535471537143717031
private theorem box27919_11_gram85_checked : box27919_11_gram85.checkToFrom row27919Orientation.signs (fun _ => false) box27919_11_gram83_right = true :=
  Tree.checkToFrom_close_eq box27919_11_gram85_run (by decide +kernel)

def box27919_11_gram83 : Tree 12 := .split 4 0x8273217332707031 1 7 (-87066100680975) box27919_11_gram84 box27919_11_gram85
private theorem box27919_11_gram83_checked : box27919_11_gram83.checkToFrom row27919Orientation.signs (fun _ => false) box27919_11_gram79_right = true :=
  Tree.checkToFrom_split_eq box27919_11_gram83_run box27919_11_gram83_left_eq box27919_11_gram83_right_eq box27919_11_gram84_checked box27919_11_gram85_checked

def box27919_11_gram79 : Tree 12 := .split 0 0x0 3 7 (54000318788071) box27919_11_gram80 box27919_11_gram83
private theorem box27919_11_gram79_checked : box27919_11_gram79.checkToFrom row27919Orientation.signs (fun _ => false) box27919_11_gram78_left = true :=
  Tree.checkToFrom_split_eq box27919_11_gram79_run box27919_11_gram79_left_eq box27919_11_gram79_right_eq box27919_11_gram80_checked box27919_11_gram83_checked

private def box27919_11_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram78_right.bind (run row27919Orientation.signs 1 0x5371))).map Grid.toRows)
private def box27919_11_gram86_run0 : Option (Grid 12) := box27919_11_gram86_run0Rows.map Grid.ofRows
private theorem box27919_11_gram86_run0_eq : (box27919_11_gram78_right.bind (run row27919Orientation.signs 1 0x5371)) = box27919_11_gram86_run0 := by decide +kernel

private theorem box27919_11_gram86_run : box27919_11_gram78_right.bind (run row27919Orientation.signs 1 0x5371) = box27919_11_gram86_run0 :=
  box27919_11_gram86_run0_eq

private def box27919_11_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_11_gram86_run0 0 0 3 7 (54000318788071) false).map Grid.toRows)
private def box27919_11_gram86_left : Option (Grid 12) := box27919_11_gram86_leftRows.map Grid.ofRows
private theorem box27919_11_gram86_left_eq : splitChild? row27919Orientation.signs box27919_11_gram86_run0 0 0 3 7 (54000318788071) false = box27919_11_gram86_left := by decide +kernel

private def box27919_11_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_11_gram86_run0 0 0 3 7 (54000318788071) true).map Grid.toRows)
private def box27919_11_gram86_right : Option (Grid 12) := box27919_11_gram86_rightRows.map Grid.ofRows
private theorem box27919_11_gram86_right_eq : splitChild? row27919Orientation.signs box27919_11_gram86_run0 0 0 3 7 (54000318788071) true = box27919_11_gram86_right := by decide +kernel

private def box27919_11_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram86_left.bind (run row27919Orientation.signs 29 0x639776326397763263b99673763263b9b387b37563729681b7856184987385739173985397537653637261528471534132708573817343717031))).map Grid.toRows)
private def box27919_11_gram87_run0 : Option (Grid 12) := box27919_11_gram87_run0Rows.map Grid.ofRows
private theorem box27919_11_gram87_run0_eq : (box27919_11_gram86_left.bind (run row27919Orientation.signs 29 0x639776326397763263b99673763263b9b387b37563729681b7856184987385739173985397537653637261528471534132708573817343717031)) = box27919_11_gram87_run0 := by decide +kernel

private theorem box27919_11_gram87_run : box27919_11_gram86_left.bind (run row27919Orientation.signs 29 0x639776326397763263b99673763263b9b387b37563729681b7856184987385739173985397537653637261528471534132708573817343717031) = box27919_11_gram87_run0 :=
  box27919_11_gram87_run0_eq

private def box27919_11_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_11_gram87_run0 0 0 1 7 (-75871531539907) false).map Grid.toRows)
private def box27919_11_gram87_left : Option (Grid 12) := box27919_11_gram87_leftRows.map Grid.ofRows
private theorem box27919_11_gram87_left_eq : splitChild? row27919Orientation.signs box27919_11_gram87_run0 0 0 1 7 (-75871531539907) false = box27919_11_gram87_left := by decide +kernel

private def box27919_11_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_11_gram87_run0 0 0 1 7 (-75871531539907) true).map Grid.toRows)
private def box27919_11_gram87_right : Option (Grid 12) := box27919_11_gram87_rightRows.map Grid.ofRows
private theorem box27919_11_gram87_right_eq : splitChild? row27919Orientation.signs box27919_11_gram87_run0 0 0 1 7 (-75871531539907) true = box27919_11_gram87_right := by decide +kernel

private def box27919_11_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram87_left.bind (run row27919Orientation.signs 32 0x32a5a395a295a574a764a793a592a35297327632a2916481639792a6a276a574a174a7649673527361732173975392537632a79164815341637032706397a194527391738173617397539453607276325471537143717031))).map Grid.toRows)
private def box27919_11_gram88_run0 : Option (Grid 12) := box27919_11_gram88_run0Rows.map Grid.ofRows
private theorem box27919_11_gram88_run0_eq : (box27919_11_gram87_left.bind (run row27919Orientation.signs 32 0x32a5a395a295a574a764a793a592a35297327632a2916481639792a6a276a574a174a7649673527361732173975392537632a79164815341637032706397a194527391738173617397539453607276325471537143717031)) = box27919_11_gram88_run0 := by decide +kernel

private def box27919_11_gram88_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram88_run0.bind (run row27919Orientation.signs 12 0x32a5a395a295a574a764a793a592a35297327632a2916481))).map Grid.toRows)
private def box27919_11_gram88_run32 : Option (Grid 12) := box27919_11_gram88_run32Rows.map Grid.ofRows
private theorem box27919_11_gram88_run32_eq : (box27919_11_gram88_run0.bind (run row27919Orientation.signs 12 0x32a5a395a295a574a764a793a592a35297327632a2916481)) = box27919_11_gram88_run32 := by decide +kernel

private theorem box27919_11_gram88_run : box27919_11_gram87_left.bind (run row27919Orientation.signs 44 0x32a5a395a295a574a764a793a592a35297327632a2916481639792a6a276a574a174a7649673527361732173975392537632a79164815341637032706397a194527391738173617397539453607276325471537143717031) = box27919_11_gram88_run32 :=
  run_from_eq row27919Orientation.signs 32 12 0x32a5a395a295a574a764a793a592a35297327632a2916481639792a6a276a574a174a7649673527361732173975392537632a79164815341637032706397a194527391738173617397539453607276325471537143717031 box27919_11_gram88_run0_eq (box27919_11_gram88_run32_eq)

def box27919_11_gram88 : Tree 12 := .close 44 0x32a5a395a295a574a764a793a592a35297327632a2916481639792a6a276a574a174a7649673527361732173975392537632a79164815341637032706397a194527391738173617397539453607276325471537143717031
private theorem box27919_11_gram88_checked : box27919_11_gram88.checkToFrom row27919Orientation.signs (fun _ => false) box27919_11_gram87_left = true :=
  Tree.checkToFrom_close_eq box27919_11_gram88_run (by decide +kernel)

private def box27919_11_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram87_right.bind (run row27919Orientation.signs 30 0x32a5a395a295a574a764a793a593a35297327632639792a6a276a574a7647632a791647153413270a194967352739173617394539253547143717031))).map Grid.toRows)
private def box27919_11_gram89_run0 : Option (Grid 12) := box27919_11_gram89_run0Rows.map Grid.ofRows
private theorem box27919_11_gram89_run0_eq : (box27919_11_gram87_right.bind (run row27919Orientation.signs 30 0x32a5a395a295a574a764a793a593a35297327632639792a6a276a574a7647632a791647153413270a194967352739173617394539253547143717031)) = box27919_11_gram89_run0 := by decide +kernel

private theorem box27919_11_gram89_run : box27919_11_gram87_right.bind (run row27919Orientation.signs 30 0x32a5a395a295a574a764a793a593a35297327632639792a6a276a574a7647632a791647153413270a194967352739173617394539253547143717031) = box27919_11_gram89_run0 :=
  box27919_11_gram89_run0_eq

def box27919_11_gram89 : Tree 12 := .close 30 0x32a5a395a295a574a764a793a593a35297327632639792a6a276a574a7647632a791647153413270a194967352739173617394539253547143717031
private theorem box27919_11_gram89_checked : box27919_11_gram89.checkToFrom row27919Orientation.signs (fun _ => false) box27919_11_gram87_right = true :=
  Tree.checkToFrom_close_eq box27919_11_gram89_run (by decide +kernel)

def box27919_11_gram87 : Tree 12 := .split 29 0x639776326397763263b99673763263b9b387b37563729681b7856184987385739173985397537653637261528471534132708573817343717031 1 7 (-75871531539907) box27919_11_gram88 box27919_11_gram89
private theorem box27919_11_gram87_checked : box27919_11_gram87.checkToFrom row27919Orientation.signs (fun _ => false) box27919_11_gram86_left = true :=
  Tree.checkToFrom_split_eq box27919_11_gram87_run box27919_11_gram87_left_eq box27919_11_gram87_right_eq box27919_11_gram88_checked box27919_11_gram89_checked

private def box27919_11_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram86_right.bind (run row27919Orientation.signs 32 0x63977632639776326397763263977632639776326397763263b996736372763263b99683637263b9b387968376536372b78163b9b375b175765363729681b387b7856184987385739753765363726152987184715341327091738173975343717031))).map Grid.toRows)
private def box27919_11_gram90_run0 : Option (Grid 12) := box27919_11_gram90_run0Rows.map Grid.ofRows
private theorem box27919_11_gram90_run0_eq : (box27919_11_gram86_right.bind (run row27919Orientation.signs 32 0x63977632639776326397763263977632639776326397763263b996736372763263b99683637263b9b387968376536372b78163b9b375b175765363729681b387b7856184987385739753765363726152987184715341327091738173975343717031)) = box27919_11_gram90_run0 := by decide +kernel

private def box27919_11_gram90_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram90_run0.bind (run row27919Orientation.signs 17 0x63977632639776326397763263977632639776326397763263b996736372763263b9))).map Grid.toRows)
private def box27919_11_gram90_run32 : Option (Grid 12) := box27919_11_gram90_run32Rows.map Grid.ofRows
private theorem box27919_11_gram90_run32_eq : (box27919_11_gram90_run0.bind (run row27919Orientation.signs 17 0x63977632639776326397763263977632639776326397763263b996736372763263b9)) = box27919_11_gram90_run32 := by decide +kernel

private theorem box27919_11_gram90_run : box27919_11_gram86_right.bind (run row27919Orientation.signs 49 0x63977632639776326397763263977632639776326397763263b996736372763263b99683637263b9b387968376536372b78163b9b375b175765363729681b387b7856184987385739753765363726152987184715341327091738173975343717031) = box27919_11_gram90_run32 :=
  run_from_eq row27919Orientation.signs 32 17 0x63977632639776326397763263977632639776326397763263b996736372763263b99683637263b9b387968376536372b78163b9b375b175765363729681b387b7856184987385739753765363726152987184715341327091738173975343717031 box27919_11_gram90_run0_eq (box27919_11_gram90_run32_eq)

private def box27919_11_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_11_gram90_run32 0 0 1 7 (-75871531539907) false).map Grid.toRows)
private def box27919_11_gram90_left : Option (Grid 12) := box27919_11_gram90_leftRows.map Grid.ofRows
private theorem box27919_11_gram90_left_eq : splitChild? row27919Orientation.signs box27919_11_gram90_run32 0 0 1 7 (-75871531539907) false = box27919_11_gram90_left := by decide +kernel

private def box27919_11_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_11_gram90_run32 0 0 1 7 (-75871531539907) true).map Grid.toRows)
private def box27919_11_gram90_right : Option (Grid 12) := box27919_11_gram90_rightRows.map Grid.ofRows
private theorem box27919_11_gram90_right_eq : splitChild? row27919Orientation.signs box27919_11_gram90_run32 0 0 1 7 (-75871531539907) true = box27919_11_gram90_right := by decide +kernel

private def box27919_11_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram90_left.bind (run row27919Orientation.signs 32 0xa354a593a352a395a295a574a764a793a592a3527632a2916481639792a6a276a574a174967352736173217392537632a7915341637032706397a194527391739753945360725471537143717031))).map Grid.toRows)
private def box27919_11_gram91_run0 : Option (Grid 12) := box27919_11_gram91_run0Rows.map Grid.ofRows
private theorem box27919_11_gram91_run0_eq : (box27919_11_gram90_left.bind (run row27919Orientation.signs 32 0xa354a593a352a395a295a574a764a793a592a3527632a2916481639792a6a276a574a174967352736173217392537632a7915341637032706397a194527391739753945360725471537143717031)) = box27919_11_gram91_run0 := by decide +kernel

private def box27919_11_gram91_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram91_run0.bind (run row27919Orientation.signs 7 0xa354a593a352a395a295a574a764))).map Grid.toRows)
private def box27919_11_gram91_run32 : Option (Grid 12) := box27919_11_gram91_run32Rows.map Grid.ofRows
private theorem box27919_11_gram91_run32_eq : (box27919_11_gram91_run0.bind (run row27919Orientation.signs 7 0xa354a593a352a395a295a574a764)) = box27919_11_gram91_run32 := by decide +kernel

private theorem box27919_11_gram91_run : box27919_11_gram90_left.bind (run row27919Orientation.signs 39 0xa354a593a352a395a295a574a764a793a592a3527632a2916481639792a6a276a574a174967352736173217392537632a7915341637032706397a194527391739753945360725471537143717031) = box27919_11_gram91_run32 :=
  run_from_eq row27919Orientation.signs 32 7 0xa354a593a352a395a295a574a764a793a592a3527632a2916481639792a6a276a574a174967352736173217392537632a7915341637032706397a194527391739753945360725471537143717031 box27919_11_gram91_run0_eq (box27919_11_gram91_run32_eq)

def box27919_11_gram91 : Tree 12 := .close 39 0xa354a593a352a395a295a574a764a793a592a3527632a2916481639792a6a276a574a174967352736173217392537632a7915341637032706397a194527391739753945360725471537143717031
private theorem box27919_11_gram91_checked : box27919_11_gram91.checkToFrom row27919Orientation.signs (fun _ => false) box27919_11_gram90_left = true :=
  Tree.checkToFrom_close_eq box27919_11_gram91_run (by decide +kernel)

private def box27919_11_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram90_right.bind (run row27919Orientation.signs 32 0x32a5a395a295a574a764a793a5939253a3527632a291647197206397618792a6a276a1946184a574a76496735273917321739753945392537632a79164815341637032706397a194908352739173817361738073975394536072763284715471537143717031))).map Grid.toRows)
private def box27919_11_gram92_run0 : Option (Grid 12) := box27919_11_gram92_run0Rows.map Grid.ofRows
private theorem box27919_11_gram92_run0_eq : (box27919_11_gram90_right.bind (run row27919Orientation.signs 32 0x32a5a395a295a574a764a793a5939253a3527632a291647197206397618792a6a276a1946184a574a76496735273917321739753945392537632a79164815341637032706397a194908352739173817361738073975394536072763284715471537143717031)) = box27919_11_gram92_run0 := by decide +kernel

private def box27919_11_gram92_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram92_run0.bind (run row27919Orientation.signs 19 0x32a5a395a295a574a764a793a5939253a3527632a291647197206397618792a6a276a1946184))).map Grid.toRows)
private def box27919_11_gram92_run32 : Option (Grid 12) := box27919_11_gram92_run32Rows.map Grid.ofRows
private theorem box27919_11_gram92_run32_eq : (box27919_11_gram92_run0.bind (run row27919Orientation.signs 19 0x32a5a395a295a574a764a793a5939253a3527632a291647197206397618792a6a276a1946184)) = box27919_11_gram92_run32 := by decide +kernel

private theorem box27919_11_gram92_run : box27919_11_gram90_right.bind (run row27919Orientation.signs 51 0x32a5a395a295a574a764a793a5939253a3527632a291647197206397618792a6a276a1946184a574a76496735273917321739753945392537632a79164815341637032706397a194908352739173817361738073975394536072763284715471537143717031) = box27919_11_gram92_run32 :=
  run_from_eq row27919Orientation.signs 32 19 0x32a5a395a295a574a764a793a5939253a3527632a291647197206397618792a6a276a1946184a574a76496735273917321739753945392537632a79164815341637032706397a194908352739173817361738073975394536072763284715471537143717031 box27919_11_gram92_run0_eq (box27919_11_gram92_run32_eq)

def box27919_11_gram92 : Tree 12 := .close 51 0x32a5a395a295a574a764a793a5939253a3527632a291647197206397618792a6a276a1946184a574a76496735273917321739753945392537632a79164815341637032706397a194908352739173817361738073975394536072763284715471537143717031
private theorem box27919_11_gram92_checked : box27919_11_gram92.checkToFrom row27919Orientation.signs (fun _ => false) box27919_11_gram90_right = true :=
  Tree.checkToFrom_close_eq box27919_11_gram92_run (by decide +kernel)

def box27919_11_gram90 : Tree 12 := .split 49 0x63977632639776326397763263977632639776326397763263b996736372763263b99683637263b9b387968376536372b78163b9b375b175765363729681b387b7856184987385739753765363726152987184715341327091738173975343717031 1 7 (-75871531539907) box27919_11_gram91 box27919_11_gram92
private theorem box27919_11_gram90_checked : box27919_11_gram90.checkToFrom row27919Orientation.signs (fun _ => false) box27919_11_gram86_right = true :=
  Tree.checkToFrom_split_eq box27919_11_gram90_run box27919_11_gram90_left_eq box27919_11_gram90_right_eq box27919_11_gram91_checked box27919_11_gram92_checked

def box27919_11_gram86 : Tree 12 := .split 1 0x5371 3 7 (54000318788071) box27919_11_gram87 box27919_11_gram90
private theorem box27919_11_gram86_checked : box27919_11_gram86.checkToFrom row27919Orientation.signs (fun _ => false) box27919_11_gram78_right = true :=
  Tree.checkToFrom_split_eq box27919_11_gram86_run box27919_11_gram86_left_eq box27919_11_gram86_right_eq box27919_11_gram87_checked box27919_11_gram90_checked

def box27919_11_gram78 : Tree 12 := .split 2 0x85418173 1 7 (-81468816110441) box27919_11_gram79 box27919_11_gram86
private theorem box27919_11_gram78_checked : box27919_11_gram78.checkToFrom row27919Orientation.signs (fun _ => false) box27919_11_gram77_left = true :=
  Tree.checkToFrom_split_eq box27919_11_gram78_run box27919_11_gram78_left_eq box27919_11_gram78_right_eq box27919_11_gram79_checked box27919_11_gram86_checked

private theorem box27919_11_gram93_run : box27919_11_gram77_right.bind (run row27919Orientation.signs 0 0x0) = box27919_11_gram77_right :=
  run_from_zero row27919Orientation.signs 0 box27919_11_gram77_right

private def box27919_11_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_11_gram77_right 0 0 1 7 (-81468816110441) false).map Grid.toRows)
private def box27919_11_gram93_left : Option (Grid 12) := box27919_11_gram93_leftRows.map Grid.ofRows
private theorem box27919_11_gram93_left_eq : splitChild? row27919Orientation.signs box27919_11_gram77_right 0 0 1 7 (-81468816110441) false = box27919_11_gram93_left := by decide +kernel

private def box27919_11_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_11_gram77_right 0 0 1 7 (-81468816110441) true).map Grid.toRows)
private def box27919_11_gram93_right : Option (Grid 12) := box27919_11_gram93_rightRows.map Grid.ofRows
private theorem box27919_11_gram93_right_eq : splitChild? row27919Orientation.signs box27919_11_gram77_right 0 0 1 7 (-81468816110441) true = box27919_11_gram93_right := by decide +kernel

private theorem box27919_11_gram94_run : box27919_11_gram93_left.bind (run row27919Orientation.signs 0 0x0) = box27919_11_gram93_left :=
  run_from_zero row27919Orientation.signs 0 box27919_11_gram93_left

private def box27919_11_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_11_gram93_left 0 0 3 7 (65402058141261) false).map Grid.toRows)
private def box27919_11_gram94_left : Option (Grid 12) := box27919_11_gram94_leftRows.map Grid.ofRows
private theorem box27919_11_gram94_left_eq : splitChild? row27919Orientation.signs box27919_11_gram93_left 0 0 3 7 (65402058141261) false = box27919_11_gram94_left := by decide +kernel

private def box27919_11_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_11_gram93_left 0 0 3 7 (65402058141261) true).map Grid.toRows)
private def box27919_11_gram94_right : Option (Grid 12) := box27919_11_gram94_rightRows.map Grid.ofRows
private theorem box27919_11_gram94_right_eq : splitChild? row27919Orientation.signs box27919_11_gram93_left 0 0 3 7 (65402058141261) true = box27919_11_gram94_right := by decide +kernel

private def box27919_11_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram94_left.bind (run row27919Orientation.signs 3 0x217332707031))).map Grid.toRows)
private def box27919_11_gram95_run0 : Option (Grid 12) := box27919_11_gram95_run0Rows.map Grid.ofRows
private theorem box27919_11_gram95_run0_eq : (box27919_11_gram94_left.bind (run row27919Orientation.signs 3 0x217332707031)) = box27919_11_gram95_run0 := by decide +kernel

private theorem box27919_11_gram95_run : box27919_11_gram94_left.bind (run row27919Orientation.signs 3 0x217332707031) = box27919_11_gram95_run0 :=
  box27919_11_gram95_run0_eq

private def box27919_11_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_11_gram95_run0 0 0 1 7 (-87066100680975) false).map Grid.toRows)
private def box27919_11_gram95_left : Option (Grid 12) := box27919_11_gram95_leftRows.map Grid.ofRows
private theorem box27919_11_gram95_left_eq : splitChild? row27919Orientation.signs box27919_11_gram95_run0 0 0 1 7 (-87066100680975) false = box27919_11_gram95_left := by decide +kernel

private def box27919_11_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_11_gram95_run0 0 0 1 7 (-87066100680975) true).map Grid.toRows)
private def box27919_11_gram95_right : Option (Grid 12) := box27919_11_gram95_rightRows.map Grid.ofRows
private theorem box27919_11_gram95_right_eq : splitChild? row27919Orientation.signs box27919_11_gram95_run0 0 0 1 7 (-87066100680975) true = box27919_11_gram95_right := by decide +kernel

private def box27919_11_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram95_left.bind (run row27919Orientation.signs 31 0x21a992a5a574a274a174a754a793a593a7539253a543a352a391a574a274a17452732173a79153413270a194917397539453425354715371437132717031))).map Grid.toRows)
private def box27919_11_gram96_run0 : Option (Grid 12) := box27919_11_gram96_run0Rows.map Grid.ofRows
private theorem box27919_11_gram96_run0_eq : (box27919_11_gram95_left.bind (run row27919Orientation.signs 31 0x21a992a5a574a274a174a754a793a593a7539253a543a352a391a574a274a17452732173a79153413270a194917397539453425354715371437132717031)) = box27919_11_gram96_run0 := by decide +kernel

private theorem box27919_11_gram96_run : box27919_11_gram95_left.bind (run row27919Orientation.signs 31 0x21a992a5a574a274a174a754a793a593a7539253a543a352a391a574a274a17452732173a79153413270a194917397539453425354715371437132717031) = box27919_11_gram96_run0 :=
  box27919_11_gram96_run0_eq

def box27919_11_gram96 : Tree 12 := .close 31 0x21a992a5a574a274a174a754a793a593a7539253a543a352a391a574a274a17452732173a79153413270a194917397539453425354715371437132717031
private theorem box27919_11_gram96_checked : box27919_11_gram96.checkToFrom row27919Orientation.signs (fun _ => false) box27919_11_gram95_left = true :=
  Tree.checkToFrom_close_eq box27919_11_gram96_run (by decide +kernel)

private def box27919_11_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram95_right.bind (run row27919Orientation.signs 30 0xa5323271213032a5a395a295a574a793a5939253a352a391a574a274a174527391739753a791534142313270a1949173975394535471537143717031))).map Grid.toRows)
private def box27919_11_gram97_run0 : Option (Grid 12) := box27919_11_gram97_run0Rows.map Grid.ofRows
private theorem box27919_11_gram97_run0_eq : (box27919_11_gram95_right.bind (run row27919Orientation.signs 30 0xa5323271213032a5a395a295a574a793a5939253a352a391a574a274a174527391739753a791534142313270a1949173975394535471537143717031)) = box27919_11_gram97_run0 := by decide +kernel

private theorem box27919_11_gram97_run : box27919_11_gram95_right.bind (run row27919Orientation.signs 30 0xa5323271213032a5a395a295a574a793a5939253a352a391a574a274a174527391739753a791534142313270a1949173975394535471537143717031) = box27919_11_gram97_run0 :=
  box27919_11_gram97_run0_eq

def box27919_11_gram97 : Tree 12 := .close 30 0xa5323271213032a5a395a295a574a793a5939253a352a391a574a274a174527391739753a791534142313270a1949173975394535471537143717031
private theorem box27919_11_gram97_checked : box27919_11_gram97.checkToFrom row27919Orientation.signs (fun _ => false) box27919_11_gram95_right = true :=
  Tree.checkToFrom_close_eq box27919_11_gram97_run (by decide +kernel)

def box27919_11_gram95 : Tree 12 := .split 3 0x217332707031 1 7 (-87066100680975) box27919_11_gram96 box27919_11_gram97
private theorem box27919_11_gram95_checked : box27919_11_gram95.checkToFrom row27919Orientation.signs (fun _ => false) box27919_11_gram94_left = true :=
  Tree.checkToFrom_split_eq box27919_11_gram95_run box27919_11_gram95_left_eq box27919_11_gram95_right_eq box27919_11_gram96_checked box27919_11_gram97_checked

private def box27919_11_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram94_right.bind (run row27919Orientation.signs 3 0x827332707031))).map Grid.toRows)
private def box27919_11_gram98_run0 : Option (Grid 12) := box27919_11_gram98_run0Rows.map Grid.ofRows
private theorem box27919_11_gram98_run0_eq : (box27919_11_gram94_right.bind (run row27919Orientation.signs 3 0x827332707031)) = box27919_11_gram98_run0 := by decide +kernel

private theorem box27919_11_gram98_run : box27919_11_gram94_right.bind (run row27919Orientation.signs 3 0x827332707031) = box27919_11_gram98_run0 :=
  box27919_11_gram98_run0_eq

private def box27919_11_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_11_gram98_run0 0 0 1 7 (-87066100680975) false).map Grid.toRows)
private def box27919_11_gram98_left : Option (Grid 12) := box27919_11_gram98_leftRows.map Grid.ofRows
private theorem box27919_11_gram98_left_eq : splitChild? row27919Orientation.signs box27919_11_gram98_run0 0 0 1 7 (-87066100680975) false = box27919_11_gram98_left := by decide +kernel

private def box27919_11_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_11_gram98_run0 0 0 1 7 (-87066100680975) true).map Grid.toRows)
private def box27919_11_gram98_right : Option (Grid 12) := box27919_11_gram98_rightRows.map Grid.ofRows
private theorem box27919_11_gram98_right_eq : splitChild? row27919Orientation.signs box27919_11_gram98_run0 0 0 1 7 (-87066100680975) true = box27919_11_gram98_right := by decide +kernel

private def box27919_11_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram98_left.bind (run row27919Orientation.signs 30 0xa354a593a352a395a295a574a793a5939253a3525287a574a274a79142715341423121803270a1948573917380739753945354715371437182717031))).map Grid.toRows)
private def box27919_11_gram99_run0 : Option (Grid 12) := box27919_11_gram99_run0Rows.map Grid.ofRows
private theorem box27919_11_gram99_run0_eq : (box27919_11_gram98_left.bind (run row27919Orientation.signs 30 0xa354a593a352a395a295a574a793a5939253a3525287a574a274a79142715341423121803270a1948573917380739753945354715371437182717031)) = box27919_11_gram99_run0 := by decide +kernel

private theorem box27919_11_gram99_run : box27919_11_gram98_left.bind (run row27919Orientation.signs 30 0xa354a593a352a395a295a574a793a5939253a3525287a574a274a79142715341423121803270a1948573917380739753945354715371437182717031) = box27919_11_gram99_run0 :=
  box27919_11_gram99_run0_eq

def box27919_11_gram99 : Tree 12 := .close 30 0xa354a593a352a395a295a574a793a5939253a3525287a574a274a79142715341423121803270a1948573917380739753945354715371437182717031
private theorem box27919_11_gram99_checked : box27919_11_gram99.checkToFrom row27919Orientation.signs (fun _ => false) box27919_11_gram98_left = true :=
  Tree.checkToFrom_close_eq box27919_11_gram99_run (by decide +kernel)

private def box27919_11_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram98_right.bind (run row27919Orientation.signs 29 0xa354a593a352a395a295a574a274a793a5939253a352a574a27452739753a7915341423121803270a19491738073975394535471537143717031))).map Grid.toRows)
private def box27919_11_gram100_run0 : Option (Grid 12) := box27919_11_gram100_run0Rows.map Grid.ofRows
private theorem box27919_11_gram100_run0_eq : (box27919_11_gram98_right.bind (run row27919Orientation.signs 29 0xa354a593a352a395a295a574a274a793a5939253a352a574a27452739753a7915341423121803270a19491738073975394535471537143717031)) = box27919_11_gram100_run0 := by decide +kernel

private theorem box27919_11_gram100_run : box27919_11_gram98_right.bind (run row27919Orientation.signs 29 0xa354a593a352a395a295a574a274a793a5939253a352a574a27452739753a7915341423121803270a19491738073975394535471537143717031) = box27919_11_gram100_run0 :=
  box27919_11_gram100_run0_eq

def box27919_11_gram100 : Tree 12 := .close 29 0xa354a593a352a395a295a574a274a793a5939253a352a574a27452739753a7915341423121803270a19491738073975394535471537143717031
private theorem box27919_11_gram100_checked : box27919_11_gram100.checkToFrom row27919Orientation.signs (fun _ => false) box27919_11_gram98_right = true :=
  Tree.checkToFrom_close_eq box27919_11_gram100_run (by decide +kernel)

def box27919_11_gram98 : Tree 12 := .split 3 0x827332707031 1 7 (-87066100680975) box27919_11_gram99 box27919_11_gram100
private theorem box27919_11_gram98_checked : box27919_11_gram98.checkToFrom row27919Orientation.signs (fun _ => false) box27919_11_gram94_right = true :=
  Tree.checkToFrom_split_eq box27919_11_gram98_run box27919_11_gram98_left_eq box27919_11_gram98_right_eq box27919_11_gram99_checked box27919_11_gram100_checked

def box27919_11_gram94 : Tree 12 := .split 0 0x0 3 7 (65402058141261) box27919_11_gram95 box27919_11_gram98
private theorem box27919_11_gram94_checked : box27919_11_gram94.checkToFrom row27919Orientation.signs (fun _ => false) box27919_11_gram93_left = true :=
  Tree.checkToFrom_split_eq box27919_11_gram94_run box27919_11_gram94_left_eq box27919_11_gram94_right_eq box27919_11_gram95_checked box27919_11_gram98_checked

private def box27919_11_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram93_right.bind (run row27919Orientation.signs 5 0x98719173817397535371))).map Grid.toRows)
private def box27919_11_gram101_run0 : Option (Grid 12) := box27919_11_gram101_run0Rows.map Grid.ofRows
private theorem box27919_11_gram101_run0_eq : (box27919_11_gram93_right.bind (run row27919Orientation.signs 5 0x98719173817397535371)) = box27919_11_gram101_run0 := by decide +kernel

private theorem box27919_11_gram101_run : box27919_11_gram93_right.bind (run row27919Orientation.signs 5 0x98719173817397535371) = box27919_11_gram101_run0 :=
  box27919_11_gram101_run0_eq

private def box27919_11_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_11_gram101_run0 0 0 3 7 (65402058141261) false).map Grid.toRows)
private def box27919_11_gram101_left : Option (Grid 12) := box27919_11_gram101_leftRows.map Grid.ofRows
private theorem box27919_11_gram101_left_eq : splitChild? row27919Orientation.signs box27919_11_gram101_run0 0 0 3 7 (65402058141261) false = box27919_11_gram101_left := by decide +kernel

private def box27919_11_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_11_gram101_run0 0 0 3 7 (65402058141261) true).map Grid.toRows)
private def box27919_11_gram101_right : Option (Grid 12) := box27919_11_gram101_rightRows.map Grid.ofRows
private theorem box27919_11_gram101_right_eq : splitChild? row27919Orientation.signs box27919_11_gram101_run0 0 0 3 7 (65402058141261) true = box27919_11_gram101_right := by decide +kernel

private def box27919_11_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram101_left.bind (run row27919Orientation.signs 16 0xb375b1759681b785618498738573917321739753615284715341327043717031))).map Grid.toRows)
private def box27919_11_gram102_run0 : Option (Grid 12) := box27919_11_gram102_run0Rows.map Grid.ofRows
private theorem box27919_11_gram102_run0_eq : (box27919_11_gram101_left.bind (run row27919Orientation.signs 16 0xb375b1759681b785618498738573917321739753615284715341327043717031)) = box27919_11_gram102_run0 := by decide +kernel

private theorem box27919_11_gram102_run : box27919_11_gram101_left.bind (run row27919Orientation.signs 16 0xb375b1759681b785618498738573917321739753615284715341327043717031) = box27919_11_gram102_run0 :=
  box27919_11_gram102_run0_eq

private def box27919_11_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_11_gram102_run0 0 0 1 7 (-75871531539907) false).map Grid.toRows)
private def box27919_11_gram102_left : Option (Grid 12) := box27919_11_gram102_leftRows.map Grid.ofRows
private theorem box27919_11_gram102_left_eq : splitChild? row27919Orientation.signs box27919_11_gram102_run0 0 0 1 7 (-75871531539907) false = box27919_11_gram102_left := by decide +kernel

private def box27919_11_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_11_gram102_run0 0 0 1 7 (-75871531539907) true).map Grid.toRows)
private def box27919_11_gram102_right : Option (Grid 12) := box27919_11_gram102_rightRows.map Grid.ofRows
private theorem box27919_11_gram102_right_eq : splitChild? row27919Orientation.signs box27919_11_gram102_run0 0 0 1 7 (-75871531539907) true = box27919_11_gram102_right := by decide +kernel

private def box27919_11_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram102_left.bind (run row27919Orientation.signs 32 0x51a4a174a754a793a593a192a35292a6a295a574a274a793a5939253a352967060b9b084a574a274908398739673527391732173975363727632a79176818471534142314031327063b961b8b387b785b475a194857391738173217380739753945363726072b78176815471537143717031))).map Grid.toRows)
private def box27919_11_gram103_run0 : Option (Grid 12) := box27919_11_gram103_run0Rows.map Grid.ofRows
private theorem box27919_11_gram103_run0_eq : (box27919_11_gram102_left.bind (run row27919Orientation.signs 32 0x51a4a174a754a793a593a192a35292a6a295a574a274a793a5939253a352967060b9b084a574a274908398739673527391732173975363727632a79176818471534142314031327063b961b8b387b785b475a194857391738173217380739753945363726072b78176815471537143717031)) = box27919_11_gram103_run0 := by decide +kernel

private def box27919_11_gram103_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram103_run0.bind (run row27919Orientation.signs 25 0x51a4a174a754a793a593a192a35292a6a295a574a274a793a5939253a352967060b9b084a574a27490839873967352739173))).map Grid.toRows)
private def box27919_11_gram103_run32 : Option (Grid 12) := box27919_11_gram103_run32Rows.map Grid.ofRows
private theorem box27919_11_gram103_run32_eq : (box27919_11_gram103_run0.bind (run row27919Orientation.signs 25 0x51a4a174a754a793a593a192a35292a6a295a574a274a793a5939253a352967060b9b084a574a27490839873967352739173)) = box27919_11_gram103_run32 := by decide +kernel

private theorem box27919_11_gram103_run : box27919_11_gram102_left.bind (run row27919Orientation.signs 57 0x51a4a174a754a793a593a192a35292a6a295a574a274a793a5939253a352967060b9b084a574a274908398739673527391732173975363727632a79176818471534142314031327063b961b8b387b785b475a194857391738173217380739753945363726072b78176815471537143717031) = box27919_11_gram103_run32 :=
  run_from_eq row27919Orientation.signs 32 25 0x51a4a174a754a793a593a192a35292a6a295a574a274a793a5939253a352967060b9b084a574a274908398739673527391732173975363727632a79176818471534142314031327063b961b8b387b785b475a194857391738173217380739753945363726072b78176815471537143717031 box27919_11_gram103_run0_eq (box27919_11_gram103_run32_eq)

def box27919_11_gram103 : Tree 12 := .close 57 0x51a4a174a754a793a593a192a35292a6a295a574a274a793a5939253a352967060b9b084a574a274908398739673527391732173975363727632a79176818471534142314031327063b961b8b387b785b475a194857391738173217380739753945363726072b78176815471537143717031
private theorem box27919_11_gram103_checked : box27919_11_gram103.checkToFrom row27919Orientation.signs (fun _ => false) box27919_11_gram102_left = true :=
  Tree.checkToFrom_close_eq box27919_11_gram103_run (by decide +kernel)

private def box27919_11_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram102_right.bind (run row27919Orientation.signs 28 0xa5323271213032a5a395a295a574a274a793a5939253a352a574a27452739753a791534142313270a1949173975394535471537143717031))).map Grid.toRows)
private def box27919_11_gram104_run0 : Option (Grid 12) := box27919_11_gram104_run0Rows.map Grid.ofRows
private theorem box27919_11_gram104_run0_eq : (box27919_11_gram102_right.bind (run row27919Orientation.signs 28 0xa5323271213032a5a395a295a574a274a793a5939253a352a574a27452739753a791534142313270a1949173975394535471537143717031)) = box27919_11_gram104_run0 := by decide +kernel

private theorem box27919_11_gram104_run : box27919_11_gram102_right.bind (run row27919Orientation.signs 28 0xa5323271213032a5a395a295a574a274a793a5939253a352a574a27452739753a791534142313270a1949173975394535471537143717031) = box27919_11_gram104_run0 :=
  box27919_11_gram104_run0_eq

def box27919_11_gram104 : Tree 12 := .close 28 0xa5323271213032a5a395a295a574a274a793a5939253a352a574a27452739753a791534142313270a1949173975394535471537143717031
private theorem box27919_11_gram104_checked : box27919_11_gram104.checkToFrom row27919Orientation.signs (fun _ => false) box27919_11_gram102_right = true :=
  Tree.checkToFrom_close_eq box27919_11_gram104_run (by decide +kernel)

def box27919_11_gram102 : Tree 12 := .split 16 0xb375b1759681b785618498738573917321739753615284715341327043717031 1 7 (-75871531539907) box27919_11_gram103 box27919_11_gram104
private theorem box27919_11_gram102_checked : box27919_11_gram102.checkToFrom row27919Orientation.signs (fun _ => false) box27919_11_gram101_left = true :=
  Tree.checkToFrom_split_eq box27919_11_gram102_run box27919_11_gram102_left_eq box27919_11_gram102_right_eq box27919_11_gram103_checked box27919_11_gram104_checked

private def box27919_11_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram101_right.bind (run row27919Orientation.signs 4 0x2173327097837031))).map Grid.toRows)
private def box27919_11_gram105_run0 : Option (Grid 12) := box27919_11_gram105_run0Rows.map Grid.ofRows
private theorem box27919_11_gram105_run0_eq : (box27919_11_gram101_right.bind (run row27919Orientation.signs 4 0x2173327097837031)) = box27919_11_gram105_run0 := by decide +kernel

private theorem box27919_11_gram105_run : box27919_11_gram101_right.bind (run row27919Orientation.signs 4 0x2173327097837031) = box27919_11_gram105_run0 :=
  box27919_11_gram105_run0_eq

private def box27919_11_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_11_gram105_run0 0 0 1 7 (-75871531539907) false).map Grid.toRows)
private def box27919_11_gram105_left : Option (Grid 12) := box27919_11_gram105_leftRows.map Grid.ofRows
private theorem box27919_11_gram105_left_eq : splitChild? row27919Orientation.signs box27919_11_gram105_run0 0 0 1 7 (-75871531539907) false = box27919_11_gram105_left := by decide +kernel

private def box27919_11_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_11_gram105_run0 0 0 1 7 (-75871531539907) true).map Grid.toRows)
private def box27919_11_gram105_right : Option (Grid 12) := box27919_11_gram105_rightRows.map Grid.ofRows
private theorem box27919_11_gram105_right_eq : splitChild? row27919Orientation.signs box27919_11_gram105_run0 0 0 1 7 (-75871531539907) true = box27919_11_gram105_right := by decide +kernel

private def box27919_11_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram105_left.bind (run row27919Orientation.signs 32 0x32a5a395a574a274a754a793a593a753a543a352a395a295a574a274a793a5939253a352a574a274a79142313270a1945273917321739753945354715371437132717031))).map Grid.toRows)
private def box27919_11_gram106_run0 : Option (Grid 12) := box27919_11_gram106_run0Rows.map Grid.ofRows
private theorem box27919_11_gram106_run0_eq : (box27919_11_gram105_left.bind (run row27919Orientation.signs 32 0x32a5a395a574a274a754a793a593a753a543a352a395a295a574a274a793a5939253a352a574a274a79142313270a1945273917321739753945354715371437132717031)) = box27919_11_gram106_run0 := by decide +kernel

private def box27919_11_gram106_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram106_run0.bind (run row27919Orientation.signs 2 0x32a5a395))).map Grid.toRows)
private def box27919_11_gram106_run32 : Option (Grid 12) := box27919_11_gram106_run32Rows.map Grid.ofRows
private theorem box27919_11_gram106_run32_eq : (box27919_11_gram106_run0.bind (run row27919Orientation.signs 2 0x32a5a395)) = box27919_11_gram106_run32 := by decide +kernel

private theorem box27919_11_gram106_run : box27919_11_gram105_left.bind (run row27919Orientation.signs 34 0x32a5a395a574a274a754a793a593a753a543a352a395a295a574a274a793a5939253a352a574a274a79142313270a1945273917321739753945354715371437132717031) = box27919_11_gram106_run32 :=
  run_from_eq row27919Orientation.signs 32 2 0x32a5a395a574a274a754a793a593a753a543a352a395a295a574a274a793a5939253a352a574a274a79142313270a1945273917321739753945354715371437132717031 box27919_11_gram106_run0_eq (box27919_11_gram106_run32_eq)

def box27919_11_gram106 : Tree 12 := .close 34 0x32a5a395a574a274a754a793a593a753a543a352a395a295a574a274a793a5939253a352a574a274a79142313270a1945273917321739753945354715371437132717031
private theorem box27919_11_gram106_checked : box27919_11_gram106.checkToFrom row27919Orientation.signs (fun _ => false) box27919_11_gram105_left = true :=
  Tree.checkToFrom_close_eq box27919_11_gram106_run (by decide +kernel)

private def box27919_11_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram105_right.bind (run row27919Orientation.signs 32 0xa054a593a092a072a352a742a2914231213092a532a5a395a295a095a574a174a793a593a352a29192b6a574a274a17452732173b2539253a7915341a041423140313270b387b785a1949083987385735273917380735073975394535471537143717031))).map Grid.toRows)
private def box27919_11_gram107_run0 : Option (Grid 12) := box27919_11_gram107_run0Rows.map Grid.ofRows
private theorem box27919_11_gram107_run0_eq : (box27919_11_gram105_right.bind (run row27919Orientation.signs 32 0xa054a593a092a072a352a742a2914231213092a532a5a395a295a095a574a174a793a593a352a29192b6a574a274a17452732173b2539253a7915341a041423140313270b387b785a1949083987385735273917380735073975394535471537143717031)) = box27919_11_gram107_run0 := by decide +kernel

private def box27919_11_gram107_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram107_run0.bind (run row27919Orientation.signs 18 0xa054a593a092a072a352a742a2914231213092a532a5a395a295a095a574a174a793a593))).map Grid.toRows)
private def box27919_11_gram107_run32 : Option (Grid 12) := box27919_11_gram107_run32Rows.map Grid.ofRows
private theorem box27919_11_gram107_run32_eq : (box27919_11_gram107_run0.bind (run row27919Orientation.signs 18 0xa054a593a092a072a352a742a2914231213092a532a5a395a295a095a574a174a793a593)) = box27919_11_gram107_run32 := by decide +kernel

private theorem box27919_11_gram107_run : box27919_11_gram105_right.bind (run row27919Orientation.signs 50 0xa054a593a092a072a352a742a2914231213092a532a5a395a295a095a574a174a793a593a352a29192b6a574a274a17452732173b2539253a7915341a041423140313270b387b785a1949083987385735273917380735073975394535471537143717031) = box27919_11_gram107_run32 :=
  run_from_eq row27919Orientation.signs 32 18 0xa054a593a092a072a352a742a2914231213092a532a5a395a295a095a574a174a793a593a352a29192b6a574a274a17452732173b2539253a7915341a041423140313270b387b785a1949083987385735273917380735073975394535471537143717031 box27919_11_gram107_run0_eq (box27919_11_gram107_run32_eq)

def box27919_11_gram107 : Tree 12 := .close 50 0xa054a593a092a072a352a742a2914231213092a532a5a395a295a095a574a174a793a593a352a29192b6a574a274a17452732173b2539253a7915341a041423140313270b387b785a1949083987385735273917380735073975394535471537143717031
private theorem box27919_11_gram107_checked : box27919_11_gram107.checkToFrom row27919Orientation.signs (fun _ => false) box27919_11_gram105_right = true :=
  Tree.checkToFrom_close_eq box27919_11_gram107_run (by decide +kernel)

def box27919_11_gram105 : Tree 12 := .split 4 0x2173327097837031 1 7 (-75871531539907) box27919_11_gram106 box27919_11_gram107
private theorem box27919_11_gram105_checked : box27919_11_gram105.checkToFrom row27919Orientation.signs (fun _ => false) box27919_11_gram101_right = true :=
  Tree.checkToFrom_split_eq box27919_11_gram105_run box27919_11_gram105_left_eq box27919_11_gram105_right_eq box27919_11_gram106_checked box27919_11_gram107_checked

def box27919_11_gram101 : Tree 12 := .split 5 0x98719173817397535371 3 7 (65402058141261) box27919_11_gram102 box27919_11_gram105
private theorem box27919_11_gram101_checked : box27919_11_gram101.checkToFrom row27919Orientation.signs (fun _ => false) box27919_11_gram93_right = true :=
  Tree.checkToFrom_split_eq box27919_11_gram101_run box27919_11_gram101_left_eq box27919_11_gram101_right_eq box27919_11_gram102_checked box27919_11_gram105_checked

def box27919_11_gram93 : Tree 12 := .split 0 0x0 1 7 (-81468816110441) box27919_11_gram94 box27919_11_gram101
private theorem box27919_11_gram93_checked : box27919_11_gram93.checkToFrom row27919Orientation.signs (fun _ => false) box27919_11_gram77_right = true :=
  Tree.checkToFrom_split_eq box27919_11_gram93_run box27919_11_gram93_left_eq box27919_11_gram93_right_eq box27919_11_gram94_checked box27919_11_gram101_checked

def box27919_11_gram77 : Tree 12 := .split 3 0x854143755471 3 7 (59701188464666) box27919_11_gram78 box27919_11_gram93
theorem box27919_11_gram77_checked : box27919_11_gram77.checkToFrom row27919Orientation.signs (fun _ => false) box27919_11_gram53_right = true :=
  Tree.checkToFrom_split_eq box27919_11_gram77_run box27919_11_gram77_left_eq box27919_11_gram77_right_eq box27919_11_gram78_checked box27919_11_gram93_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
