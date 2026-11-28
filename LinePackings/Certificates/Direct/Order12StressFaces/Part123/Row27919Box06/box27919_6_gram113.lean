module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box06.Bounds

/-! # Gram checks for row 27919 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27919_6_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_6_gram25_right.bind (run row27919Orientation.signs 7 0x7154547171545471854171545471))).map Grid.toRows)
private def box27919_6_gram113_run0 : Option (Grid 12) := box27919_6_gram113_run0Rows.map Grid.ofRows
private theorem box27919_6_gram113_run0_eq : (box27919_6_gram25_right.bind (run row27919Orientation.signs 7 0x7154547171545471854171545471)) = box27919_6_gram113_run0 := by decide +kernel

private theorem box27919_6_gram113_run : box27919_6_gram25_right.bind (run row27919Orientation.signs 7 0x7154547171545471854171545471) = box27919_6_gram113_run0 :=
  box27919_6_gram113_run0_eq

private def box27919_6_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_6_gram113_run0 0 0 3 7 (66641564686244) false).map Grid.toRows)
private def box27919_6_gram113_left : Option (Grid 12) := box27919_6_gram113_leftRows.map Grid.ofRows
private theorem box27919_6_gram113_left_eq : splitChild? row27919Orientation.signs box27919_6_gram113_run0 0 0 3 7 (66641564686244) false = box27919_6_gram113_left := by decide +kernel

private def box27919_6_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_6_gram113_run0 0 0 3 7 (66641564686244) true).map Grid.toRows)
private def box27919_6_gram113_right : Option (Grid 12) := box27919_6_gram113_rightRows.map Grid.ofRows
private theorem box27919_6_gram113_right_eq : splitChild? row27919Orientation.signs box27919_6_gram113_run0 0 0 3 7 (66641564686244) true = box27919_6_gram113_right := by decide +kernel

private def box27919_6_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_6_gram113_left.bind (run row27919Orientation.signs 22 0x94509053534150414031437171545471715454717154547197b8b785437571549853b7818571547150717031))).map Grid.toRows)
private def box27919_6_gram114_run0 : Option (Grid 12) := box27919_6_gram114_run0Rows.map Grid.ofRows
private theorem box27919_6_gram114_run0_eq : (box27919_6_gram113_left.bind (run row27919Orientation.signs 22 0x94509053534150414031437171545471715454717154547197b8b785437571549853b7818571547150717031)) = box27919_6_gram114_run0 := by decide +kernel

private theorem box27919_6_gram114_run : box27919_6_gram113_left.bind (run row27919Orientation.signs 22 0x94509053534150414031437171545471715454717154547197b8b785437571549853b7818571547150717031) = box27919_6_gram114_run0 :=
  box27919_6_gram114_run0_eq

private def box27919_6_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_6_gram114_run0 0 0 3 7 (43352836386111) false).map Grid.toRows)
private def box27919_6_gram114_left : Option (Grid 12) := box27919_6_gram114_leftRows.map Grid.ofRows
private theorem box27919_6_gram114_left_eq : splitChild? row27919Orientation.signs box27919_6_gram114_run0 0 0 3 7 (43352836386111) false = box27919_6_gram114_left := by decide +kernel

private def box27919_6_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_6_gram114_run0 0 0 3 7 (43352836386111) true).map Grid.toRows)
private def box27919_6_gram114_right : Option (Grid 12) := box27919_6_gram114_rightRows.map Grid.ofRows
private theorem box27919_6_gram114_right_eq : splitChild? row27919Orientation.signs box27919_6_gram114_run0 0 0 3 7 (43352836386111) true = box27919_6_gram114_right := by decide +kernel

private def box27919_6_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_6_gram114_left.bind (run row27919Orientation.signs 18 0x312032a5a395a57452732173a7913250a194527391739753945353714371507170313250))).map Grid.toRows)
private def box27919_6_gram115_run0 : Option (Grid 12) := box27919_6_gram115_run0Rows.map Grid.ofRows
private theorem box27919_6_gram115_run0_eq : (box27919_6_gram114_left.bind (run row27919Orientation.signs 18 0x312032a5a395a57452732173a7913250a194527391739753945353714371507170313250)) = box27919_6_gram115_run0 := by decide +kernel

private theorem box27919_6_gram115_run : box27919_6_gram114_left.bind (run row27919Orientation.signs 18 0x312032a5a395a57452732173a7913250a194527391739753945353714371507170313250) = box27919_6_gram115_run0 :=
  box27919_6_gram115_run0_eq

def box27919_6_gram115 : Tree 12 := .close 18 0x312032a5a395a57452732173a7913250a194527391739753945353714371507170313250
private theorem box27919_6_gram115_checked : box27919_6_gram115.checkToFrom row27919Orientation.signs (fun _ => false) box27919_6_gram114_left = true :=
  Tree.checkToFrom_close_eq box27919_6_gram115_run (by decide +kernel)

private def box27919_6_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_6_gram114_right.bind (run row27919Orientation.signs 24 0x32a5a395a295a574a793a593a2539253a3523250a574a791a19452739173975394539153534150414031327043717031))).map Grid.toRows)
private def box27919_6_gram116_run0 : Option (Grid 12) := box27919_6_gram116_run0Rows.map Grid.ofRows
private theorem box27919_6_gram116_run0_eq : (box27919_6_gram114_right.bind (run row27919Orientation.signs 24 0x32a5a395a295a574a793a593a2539253a3523250a574a791a19452739173975394539153534150414031327043717031)) = box27919_6_gram116_run0 := by decide +kernel

private theorem box27919_6_gram116_run : box27919_6_gram114_right.bind (run row27919Orientation.signs 24 0x32a5a395a295a574a793a593a2539253a3523250a574a791a19452739173975394539153534150414031327043717031) = box27919_6_gram116_run0 :=
  box27919_6_gram116_run0_eq

def box27919_6_gram116 : Tree 12 := .close 24 0x32a5a395a295a574a793a593a2539253a3523250a574a791a19452739173975394539153534150414031327043717031
private theorem box27919_6_gram116_checked : box27919_6_gram116.checkToFrom row27919Orientation.signs (fun _ => false) box27919_6_gram114_right = true :=
  Tree.checkToFrom_close_eq box27919_6_gram116_run (by decide +kernel)

def box27919_6_gram114 : Tree 12 := .split 22 0x94509053534150414031437171545471715454717154547197b8b785437571549853b7818571547150717031 3 7 (43352836386111) box27919_6_gram115 box27919_6_gram116
private theorem box27919_6_gram114_checked : box27919_6_gram114.checkToFrom row27919Orientation.signs (fun _ => false) box27919_6_gram113_left = true :=
  Tree.checkToFrom_split_eq box27919_6_gram114_run box27919_6_gram114_left_eq box27919_6_gram114_right_eq box27919_6_gram115_checked box27919_6_gram116_checked

private def box27919_6_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_6_gram113_right.bind (run row27919Orientation.signs 10 0x4375715454715371827171549783547171545471))).map Grid.toRows)
private def box27919_6_gram117_run0 : Option (Grid 12) := box27919_6_gram117_run0Rows.map Grid.ofRows
private theorem box27919_6_gram117_run0_eq : (box27919_6_gram113_right.bind (run row27919Orientation.signs 10 0x4375715454715371827171549783547171545471)) = box27919_6_gram117_run0 := by decide +kernel

private theorem box27919_6_gram117_run : box27919_6_gram113_right.bind (run row27919Orientation.signs 10 0x4375715454715371827171549783547171545471) = box27919_6_gram117_run0 :=
  box27919_6_gram117_run0_eq

private def box27919_6_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_6_gram117_run0 0 0 3 7 (89930292986377) false).map Grid.toRows)
private def box27919_6_gram117_left : Option (Grid 12) := box27919_6_gram117_leftRows.map Grid.ofRows
private theorem box27919_6_gram117_left_eq : splitChild? row27919Orientation.signs box27919_6_gram117_run0 0 0 3 7 (89930292986377) false = box27919_6_gram117_left := by decide +kernel

private def box27919_6_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_6_gram117_run0 0 0 3 7 (89930292986377) true).map Grid.toRows)
private def box27919_6_gram117_right : Option (Grid 12) := box27919_6_gram117_rightRows.map Grid.ofRows
private theorem box27919_6_gram117_right_eq : splitChild? row27919Orientation.signs box27919_6_gram117_run0 0 0 3 7 (89930292986377) true = box27919_6_gram117_right := by decide +kernel

private def box27919_6_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_6_gram117_left.bind (run row27919Orientation.signs 11 0x97835341987080739753905350435371437150717031))).map Grid.toRows)
private def box27919_6_gram118_run0 : Option (Grid 12) := box27919_6_gram118_run0Rows.map Grid.ofRows
private theorem box27919_6_gram118_run0_eq : (box27919_6_gram117_left.bind (run row27919Orientation.signs 11 0x97835341987080739753905350435371437150717031)) = box27919_6_gram118_run0 := by decide +kernel

private theorem box27919_6_gram118_run : box27919_6_gram117_left.bind (run row27919Orientation.signs 11 0x97835341987080739753905350435371437150717031) = box27919_6_gram118_run0 :=
  box27919_6_gram118_run0_eq

private def box27919_6_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_6_gram118_run0 0 0 3 7 (78285928836310) false).map Grid.toRows)
private def box27919_6_gram118_left : Option (Grid 12) := box27919_6_gram118_leftRows.map Grid.ofRows
private theorem box27919_6_gram118_left_eq : splitChild? row27919Orientation.signs box27919_6_gram118_run0 0 0 3 7 (78285928836310) false = box27919_6_gram118_left := by decide +kernel

private def box27919_6_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_6_gram118_run0 0 0 3 7 (78285928836310) true).map Grid.toRows)
private def box27919_6_gram118_right : Option (Grid 12) := box27919_6_gram118_rightRows.map Grid.ofRows
private theorem box27919_6_gram118_right_eq : splitChild? row27919Orientation.signs box27919_6_gram118_run0 0 0 3 7 (78285928836310) true = box27919_6_gram118_right := by decide +kernel

private def box27919_6_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_6_gram118_left.bind (run row27919Orientation.signs 15 0x32a5a395a5745273a79153413270a1949783987391739753945343717031))).map Grid.toRows)
private def box27919_6_gram119_run0 : Option (Grid 12) := box27919_6_gram119_run0Rows.map Grid.ofRows
private theorem box27919_6_gram119_run0_eq : (box27919_6_gram118_left.bind (run row27919Orientation.signs 15 0x32a5a395a5745273a79153413270a1949783987391739753945343717031)) = box27919_6_gram119_run0 := by decide +kernel

private theorem box27919_6_gram119_run : box27919_6_gram118_left.bind (run row27919Orientation.signs 15 0x32a5a395a5745273a79153413270a1949783987391739753945343717031) = box27919_6_gram119_run0 :=
  box27919_6_gram119_run0_eq

def box27919_6_gram119 : Tree 12 := .close 15 0x32a5a395a5745273a79153413270a1949783987391739753945343717031
private theorem box27919_6_gram119_checked : box27919_6_gram119.checkToFrom row27919Orientation.signs (fun _ => false) box27919_6_gram118_left = true :=
  Tree.checkToFrom_close_eq box27919_6_gram119_run (by decide +kernel)

private def box27919_6_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_6_gram118_right.bind (run row27919Orientation.signs 30 0x412042a992a5a29592a4a574a274527394539253a7914271534121803270a19497839873827352739173807397539453425353714371327170313270))).map Grid.toRows)
private def box27919_6_gram120_run0 : Option (Grid 12) := box27919_6_gram120_run0Rows.map Grid.ofRows
private theorem box27919_6_gram120_run0_eq : (box27919_6_gram118_right.bind (run row27919Orientation.signs 30 0x412042a992a5a29592a4a574a274527394539253a7914271534121803270a19497839873827352739173807397539453425353714371327170313270)) = box27919_6_gram120_run0 := by decide +kernel

private theorem box27919_6_gram120_run : box27919_6_gram118_right.bind (run row27919Orientation.signs 30 0x412042a992a5a29592a4a574a274527394539253a7914271534121803270a19497839873827352739173807397539453425353714371327170313270) = box27919_6_gram120_run0 :=
  box27919_6_gram120_run0_eq

def box27919_6_gram120 : Tree 12 := .close 30 0x412042a992a5a29592a4a574a274527394539253a7914271534121803270a19497839873827352739173807397539453425353714371327170313270
private theorem box27919_6_gram120_checked : box27919_6_gram120.checkToFrom row27919Orientation.signs (fun _ => false) box27919_6_gram118_right = true :=
  Tree.checkToFrom_close_eq box27919_6_gram120_run (by decide +kernel)

def box27919_6_gram118 : Tree 12 := .split 11 0x97835341987080739753905350435371437150717031 3 7 (78285928836310) box27919_6_gram119 box27919_6_gram120
private theorem box27919_6_gram118_checked : box27919_6_gram118.checkToFrom row27919Orientation.signs (fun _ => false) box27919_6_gram117_left = true :=
  Tree.checkToFrom_split_eq box27919_6_gram118_run box27919_6_gram118_left_eq box27919_6_gram118_right_eq box27919_6_gram119_checked box27919_6_gram120_checked

private def box27919_6_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_6_gram117_right.bind (run row27919Orientation.signs 6 0xb175b7858571213081733271))).map Grid.toRows)
private def box27919_6_gram121_run0 : Option (Grid 12) := box27919_6_gram121_run0Rows.map Grid.ofRows
private theorem box27919_6_gram121_run0_eq : (box27919_6_gram117_right.bind (run row27919Orientation.signs 6 0xb175b7858571213081733271)) = box27919_6_gram121_run0 := by decide +kernel

private theorem box27919_6_gram121_run : box27919_6_gram117_right.bind (run row27919Orientation.signs 6 0xb175b7858571213081733271) = box27919_6_gram121_run0 :=
  box27919_6_gram121_run0_eq

private def box27919_6_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_6_gram121_run0 0 0 3 7 (101574657136443) false).map Grid.toRows)
private def box27919_6_gram121_left : Option (Grid 12) := box27919_6_gram121_leftRows.map Grid.ofRows
private theorem box27919_6_gram121_left_eq : splitChild? row27919Orientation.signs box27919_6_gram121_run0 0 0 3 7 (101574657136443) false = box27919_6_gram121_left := by decide +kernel

private def box27919_6_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_6_gram121_run0 0 0 3 7 (101574657136443) true).map Grid.toRows)
private def box27919_6_gram121_right : Option (Grid 12) := box27919_6_gram121_rightRows.map Grid.ofRows
private theorem box27919_6_gram121_right_eq : splitChild? row27919Orientation.signs box27919_6_gram121_run0 0 0 3 7 (101574657136443) true = box27919_6_gram121_right := by decide +kernel

private def box27919_6_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_6_gram121_left.bind (run row27919Orientation.signs 15 0x21b6b285b1756182857182712180827061b8b78585738173807353717031))).map Grid.toRows)
private def box27919_6_gram122_run0 : Option (Grid 12) := box27919_6_gram122_run0Rows.map Grid.ofRows
private theorem box27919_6_gram122_run0_eq : (box27919_6_gram121_left.bind (run row27919Orientation.signs 15 0x21b6b285b1756182857182712180827061b8b78585738173807353717031)) = box27919_6_gram122_run0 := by decide +kernel

private theorem box27919_6_gram122_run : box27919_6_gram121_left.bind (run row27919Orientation.signs 15 0x21b6b285b1756182857182712180827061b8b78585738173807353717031) = box27919_6_gram122_run0 :=
  box27919_6_gram122_run0_eq

def box27919_6_gram122 : Tree 12 := .close 15 0x21b6b285b1756182857182712180827061b8b78585738173807353717031
private theorem box27919_6_gram122_checked : box27919_6_gram122.checkToFrom row27919Orientation.signs (fun _ => false) box27919_6_gram121_left = true :=
  Tree.checkToFrom_close_eq box27919_6_gram122_run (by decide +kernel)

private def box27919_6_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_6_gram121_right.bind (run row27919Orientation.signs 14 0x21b6b285618285718271218061b8b175827381738073b75370313210))).map Grid.toRows)
private def box27919_6_gram123_run0 : Option (Grid 12) := box27919_6_gram123_run0Rows.map Grid.ofRows
private theorem box27919_6_gram123_run0_eq : (box27919_6_gram121_right.bind (run row27919Orientation.signs 14 0x21b6b285618285718271218061b8b175827381738073b75370313210)) = box27919_6_gram123_run0 := by decide +kernel

private theorem box27919_6_gram123_run : box27919_6_gram121_right.bind (run row27919Orientation.signs 14 0x21b6b285618285718271218061b8b175827381738073b75370313210) = box27919_6_gram123_run0 :=
  box27919_6_gram123_run0_eq

def box27919_6_gram123 : Tree 12 := .close 14 0x21b6b285618285718271218061b8b175827381738073b75370313210
private theorem box27919_6_gram123_checked : box27919_6_gram123.checkToFrom row27919Orientation.signs (fun _ => false) box27919_6_gram121_right = true :=
  Tree.checkToFrom_close_eq box27919_6_gram123_run (by decide +kernel)

def box27919_6_gram121 : Tree 12 := .split 6 0xb175b7858571213081733271 3 7 (101574657136443) box27919_6_gram122 box27919_6_gram123
private theorem box27919_6_gram121_checked : box27919_6_gram121.checkToFrom row27919Orientation.signs (fun _ => false) box27919_6_gram117_right = true :=
  Tree.checkToFrom_split_eq box27919_6_gram121_run box27919_6_gram121_left_eq box27919_6_gram121_right_eq box27919_6_gram122_checked box27919_6_gram123_checked

def box27919_6_gram117 : Tree 12 := .split 10 0x4375715454715371827171549783547171545471 3 7 (89930292986377) box27919_6_gram118 box27919_6_gram121
private theorem box27919_6_gram117_checked : box27919_6_gram117.checkToFrom row27919Orientation.signs (fun _ => false) box27919_6_gram113_right = true :=
  Tree.checkToFrom_split_eq box27919_6_gram117_run box27919_6_gram117_left_eq box27919_6_gram117_right_eq box27919_6_gram118_checked box27919_6_gram121_checked

def box27919_6_gram113 : Tree 12 := .split 7 0x7154547171545471854171545471 3 7 (66641564686244) box27919_6_gram114 box27919_6_gram117
theorem box27919_6_gram113_checked : box27919_6_gram113.checkToFrom row27919Orientation.signs (fun _ => false) box27919_6_gram25_right = true :=
  Tree.checkToFrom_split_eq box27919_6_gram113_run box27919_6_gram113_left_eq box27919_6_gram113_right_eq box27919_6_gram114_checked box27919_6_gram117_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
