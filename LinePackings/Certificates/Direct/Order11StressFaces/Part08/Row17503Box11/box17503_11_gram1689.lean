module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box11.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box11.Bounds

/-! # Gram checks for row 17503 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_11_gram1689_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1669_right.bind (run row17503Orientation.signs 4 0x95a851a891839031))).map Grid.toRows)
private def box17503_11_gram1689_run0 : Option (Grid 11) := box17503_11_gram1689_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1689_run0_eq : (box17503_11_gram1669_right.bind (run row17503Orientation.signs 4 0x95a851a891839031)) = box17503_11_gram1689_run0 := by decide +kernel

private theorem box17503_11_gram1689_run : box17503_11_gram1669_right.bind (run row17503Orientation.signs 4 0x95a851a891839031) = box17503_11_gram1689_run0 :=
  box17503_11_gram1689_run0_eq

private def box17503_11_gram1689_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1689_run0 0 0 1 10 (136994537865100) false).map Grid.toRows)
private def box17503_11_gram1689_left : Option (Grid 11) := box17503_11_gram1689_leftRows.map Grid.ofRows
private theorem box17503_11_gram1689_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1689_run0 0 0 1 10 (136994537865100) false = box17503_11_gram1689_left := by decide +kernel

private def box17503_11_gram1689_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1689_run0 0 0 1 10 (136994537865100) true).map Grid.toRows)
private def box17503_11_gram1689_right : Option (Grid 11) := box17503_11_gram1689_rightRows.map Grid.ofRows
private theorem box17503_11_gram1689_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1689_run0 0 0 1 10 (136994537865100) true = box17503_11_gram1689_right := by decide +kernel

private def box17503_11_gram1690_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1689_left.bind (run row17503Orientation.signs 8 0x93a891a8a94191a83254918365714251a941612093a891a86194a9416450213091a8a941325491836571425193a891a86194a9416450213032549183657193a861944251a9416450213075a83254918387a154a1938165714251403175a853a851a850a8439887a56194918475a184a154a1a381a081a371))).map Grid.toRows)
private def box17503_11_gram1690_run0 : Option (Grid 11) := box17503_11_gram1690_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1690_run0_eq : (box17503_11_gram1689_left.bind (run row17503Orientation.signs 8 0x93a891a8a94191a83254918365714251a941612093a891a86194a9416450213091a8a941325491836571425193a891a86194a9416450213032549183657193a861944251a9416450213075a83254918387a154a1938165714251403175a853a851a850a8439887a56194918475a184a154a1a381a081a371)) = box17503_11_gram1690_run0 := by decide +kernel

private def box17503_11_gram1690_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1690_run0.bind (run row17503Orientation.signs 8 0x93a891a8a94191a83254918365714251a941612093a891a86194a9416450213091a8a941325491836571425193a891a86194a9416450213032549183657193a861944251a9416450213075a83254918387a154a1938165714251403175a853a851a850a8439887a5))).map Grid.toRows)
private def box17503_11_gram1690_run8 : Option (Grid 11) := box17503_11_gram1690_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1690_run8_eq : (box17503_11_gram1690_run0.bind (run row17503Orientation.signs 8 0x93a891a8a94191a83254918365714251a941612093a891a86194a9416450213091a8a941325491836571425193a891a86194a9416450213032549183657193a861944251a9416450213075a83254918387a154a1938165714251403175a853a851a850a8439887a5)) = box17503_11_gram1690_run8 := by decide +kernel

private def box17503_11_gram1690_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1690_run8.bind (run row17503Orientation.signs 8 0x93a891a8a94191a83254918365714251a941612093a891a86194a9416450213091a8a941325491836571425193a891a86194a9416450213032549183657193a861944251a9416450213075a83254918387a154a193816571))).map Grid.toRows)
private def box17503_11_gram1690_run16 : Option (Grid 11) := box17503_11_gram1690_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1690_run16_eq : (box17503_11_gram1690_run8.bind (run row17503Orientation.signs 8 0x93a891a8a94191a83254918365714251a941612093a891a86194a9416450213091a8a941325491836571425193a891a86194a9416450213032549183657193a861944251a9416450213075a83254918387a154a193816571)) = box17503_11_gram1690_run16 := by decide +kernel

private def box17503_11_gram1690_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1690_run16.bind (run row17503Orientation.signs 8 0x93a891a8a94191a83254918365714251a941612093a891a86194a9416450213091a8a941325491836571425193a891a86194a9416450213032549183657193a861944251a9416450))).map Grid.toRows)
private def box17503_11_gram1690_run24 : Option (Grid 11) := box17503_11_gram1690_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1690_run24_eq : (box17503_11_gram1690_run16.bind (run row17503Orientation.signs 8 0x93a891a8a94191a83254918365714251a941612093a891a86194a9416450213091a8a941325491836571425193a891a86194a9416450213032549183657193a861944251a9416450)) = box17503_11_gram1690_run24 := by decide +kernel

private def box17503_11_gram1690_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1690_run24.bind (run row17503Orientation.signs 8 0x93a891a8a94191a83254918365714251a941612093a891a86194a9416450213091a8a941325491836571425193a891a86194a94164502130))).map Grid.toRows)
private def box17503_11_gram1690_run32 : Option (Grid 11) := box17503_11_gram1690_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1690_run32_eq : (box17503_11_gram1690_run24.bind (run row17503Orientation.signs 8 0x93a891a8a94191a83254918365714251a941612093a891a86194a9416450213091a8a941325491836571425193a891a86194a94164502130)) = box17503_11_gram1690_run32 := by decide +kernel

private def box17503_11_gram1690_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1690_run32.bind (run row17503Orientation.signs 8 0x93a891a8a94191a83254918365714251a941612093a891a86194a9416450213091a8a94132549183))).map Grid.toRows)
private def box17503_11_gram1690_run40 : Option (Grid 11) := box17503_11_gram1690_run40Rows.map Grid.ofRows
private theorem box17503_11_gram1690_run40_eq : (box17503_11_gram1690_run32.bind (run row17503Orientation.signs 8 0x93a891a8a94191a83254918365714251a941612093a891a86194a9416450213091a8a94132549183)) = box17503_11_gram1690_run40 := by decide +kernel

private def box17503_11_gram1690_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1690_run40.bind (run row17503Orientation.signs 8 0x93a891a8a94191a83254918365714251a941612093a891a8))).map Grid.toRows)
private def box17503_11_gram1690_run48 : Option (Grid 11) := box17503_11_gram1690_run48Rows.map Grid.ofRows
private theorem box17503_11_gram1690_run48_eq : (box17503_11_gram1690_run40.bind (run row17503Orientation.signs 8 0x93a891a8a94191a83254918365714251a941612093a891a8)) = box17503_11_gram1690_run48 := by decide +kernel

private def box17503_11_gram1690_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1690_run48.bind (run row17503Orientation.signs 4 0x93a891a8a94191a8))).map Grid.toRows)
private def box17503_11_gram1690_run56 : Option (Grid 11) := box17503_11_gram1690_run56Rows.map Grid.ofRows
private theorem box17503_11_gram1690_run56_eq : (box17503_11_gram1690_run48.bind (run row17503Orientation.signs 4 0x93a891a8a94191a8)) = box17503_11_gram1690_run56 := by decide +kernel

private theorem box17503_11_gram1690_run : box17503_11_gram1689_left.bind (run row17503Orientation.signs 60 0x93a891a8a94191a83254918365714251a941612093a891a86194a9416450213091a8a941325491836571425193a891a86194a9416450213032549183657193a861944251a9416450213075a83254918387a154a1938165714251403175a853a851a850a8439887a56194918475a184a154a1a381a081a371) = box17503_11_gram1690_run56 :=
  run_from_eq row17503Orientation.signs 8 52 0x93a891a8a94191a83254918365714251a941612093a891a86194a9416450213091a8a941325491836571425193a891a86194a9416450213032549183657193a861944251a9416450213075a83254918387a154a1938165714251403175a853a851a850a8439887a56194918475a184a154a1a381a081a371 box17503_11_gram1690_run0_eq (run_from_eq row17503Orientation.signs 8 44 0x93a891a8a94191a83254918365714251a941612093a891a86194a9416450213091a8a941325491836571425193a891a86194a9416450213032549183657193a861944251a9416450213075a83254918387a154a1938165714251403175a853a851a850a8439887a5 box17503_11_gram1690_run8_eq (run_from_eq row17503Orientation.signs 8 36 0x93a891a8a94191a83254918365714251a941612093a891a86194a9416450213091a8a941325491836571425193a891a86194a9416450213032549183657193a861944251a9416450213075a83254918387a154a193816571 box17503_11_gram1690_run16_eq (run_from_eq row17503Orientation.signs 8 28 0x93a891a8a94191a83254918365714251a941612093a891a86194a9416450213091a8a941325491836571425193a891a86194a9416450213032549183657193a861944251a9416450 box17503_11_gram1690_run24_eq (run_from_eq row17503Orientation.signs 8 20 0x93a891a8a94191a83254918365714251a941612093a891a86194a9416450213091a8a941325491836571425193a891a86194a94164502130 box17503_11_gram1690_run32_eq (run_from_eq row17503Orientation.signs 8 12 0x93a891a8a94191a83254918365714251a941612093a891a86194a9416450213091a8a94132549183 box17503_11_gram1690_run40_eq (run_from_eq row17503Orientation.signs 8 4 0x93a891a8a94191a83254918365714251a941612093a891a8 box17503_11_gram1690_run48_eq (box17503_11_gram1690_run56_eq)))))))

private def box17503_11_gram1690_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1690_run56 0 0 1 8 (187267179800668) false).map Grid.toRows)
private def box17503_11_gram1690_left : Option (Grid 11) := box17503_11_gram1690_leftRows.map Grid.ofRows
private theorem box17503_11_gram1690_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1690_run56 0 0 1 8 (187267179800668) false = box17503_11_gram1690_left := by decide +kernel

private def box17503_11_gram1690_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1690_run56 0 0 1 8 (187267179800668) true).map Grid.toRows)
private def box17503_11_gram1690_right : Option (Grid 11) := box17503_11_gram1690_rightRows.map Grid.ofRows
private theorem box17503_11_gram1690_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1690_run56 0 0 1 8 (187267179800668) true = box17503_11_gram1690_right := by decide +kernel

private def box17503_11_gram1691_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1690_left.bind (run row17503Orientation.signs 8 0x906292313240213091a890a8429632546054a94192314031645053a891a850a8439884a1a3814381a08140818031))).map Grid.toRows)
private def box17503_11_gram1691_run0 : Option (Grid 11) := box17503_11_gram1691_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1691_run0_eq : (box17503_11_gram1690_left.bind (run row17503Orientation.signs 8 0x906292313240213091a890a8429632546054a94192314031645053a891a850a8439884a1a3814381a08140818031)) = box17503_11_gram1691_run0 := by decide +kernel

private def box17503_11_gram1691_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1691_run0.bind (run row17503Orientation.signs 8 0x906292313240213091a890a8429632546054a94192314031645053a891a8))).map Grid.toRows)
private def box17503_11_gram1691_run8 : Option (Grid 11) := box17503_11_gram1691_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1691_run8_eq : (box17503_11_gram1691_run0.bind (run row17503Orientation.signs 8 0x906292313240213091a890a8429632546054a94192314031645053a891a8)) = box17503_11_gram1691_run8 := by decide +kernel

private def box17503_11_gram1691_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1691_run8.bind (run row17503Orientation.signs 7 0x906292313240213091a890a84296))).map Grid.toRows)
private def box17503_11_gram1691_run16 : Option (Grid 11) := box17503_11_gram1691_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1691_run16_eq : (box17503_11_gram1691_run8.bind (run row17503Orientation.signs 7 0x906292313240213091a890a84296)) = box17503_11_gram1691_run16 := by decide +kernel

private theorem box17503_11_gram1691_run : box17503_11_gram1690_left.bind (run row17503Orientation.signs 23 0x906292313240213091a890a8429632546054a94192314031645053a891a850a8439884a1a3814381a08140818031) = box17503_11_gram1691_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x906292313240213091a890a8429632546054a94192314031645053a891a850a8439884a1a3814381a08140818031 box17503_11_gram1691_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x906292313240213091a890a8429632546054a94192314031645053a891a8 box17503_11_gram1691_run8_eq (box17503_11_gram1691_run16_eq))

def box17503_11_gram1691 : Tree 11 := .close 23 0x906292313240213091a890a8429632546054a94192314031645053a891a850a8439884a1a3814381a08140818031
private theorem box17503_11_gram1691_checked : box17503_11_gram1691.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1690_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1691_run (by decide +kernel)

private def box17503_11_gram1692_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1690_right.bind (run row17503Orientation.signs 8 0x9062925195419231213091a890a832546054918354a165714251a94140312130612093a853a891a851a850a8439861943254918384a1a3814381a0814251a941803164502130))).map Grid.toRows)
private def box17503_11_gram1692_run0 : Option (Grid 11) := box17503_11_gram1692_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1692_run0_eq : (box17503_11_gram1690_right.bind (run row17503Orientation.signs 8 0x9062925195419231213091a890a832546054918354a165714251a94140312130612093a853a891a851a850a8439861943254918384a1a3814381a0814251a941803164502130)) = box17503_11_gram1692_run0 := by decide +kernel

private def box17503_11_gram1692_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1692_run0.bind (run row17503Orientation.signs 8 0x9062925195419231213091a890a832546054918354a165714251a94140312130612093a853a891a851a850a8439861943254918384a1))).map Grid.toRows)
private def box17503_11_gram1692_run8 : Option (Grid 11) := box17503_11_gram1692_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1692_run8_eq : (box17503_11_gram1692_run0.bind (run row17503Orientation.signs 8 0x9062925195419231213091a890a832546054918354a165714251a94140312130612093a853a891a851a850a8439861943254918384a1)) = box17503_11_gram1692_run8 := by decide +kernel

private def box17503_11_gram1692_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1692_run8.bind (run row17503Orientation.signs 8 0x9062925195419231213091a890a832546054918354a165714251a94140312130612093a853a8))).map Grid.toRows)
private def box17503_11_gram1692_run16 : Option (Grid 11) := box17503_11_gram1692_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1692_run16_eq : (box17503_11_gram1692_run8.bind (run row17503Orientation.signs 8 0x9062925195419231213091a890a832546054918354a165714251a94140312130612093a853a8)) = box17503_11_gram1692_run16 := by decide +kernel

private def box17503_11_gram1692_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1692_run16.bind (run row17503Orientation.signs 8 0x9062925195419231213091a890a832546054918354a1))).map Grid.toRows)
private def box17503_11_gram1692_run24 : Option (Grid 11) := box17503_11_gram1692_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1692_run24_eq : (box17503_11_gram1692_run16.bind (run row17503Orientation.signs 8 0x9062925195419231213091a890a832546054918354a1)) = box17503_11_gram1692_run24 := by decide +kernel

private def box17503_11_gram1692_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1692_run24.bind (run row17503Orientation.signs 3 0x906292519541))).map Grid.toRows)
private def box17503_11_gram1692_run32 : Option (Grid 11) := box17503_11_gram1692_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1692_run32_eq : (box17503_11_gram1692_run24.bind (run row17503Orientation.signs 3 0x906292519541)) = box17503_11_gram1692_run32 := by decide +kernel

private theorem box17503_11_gram1692_run : box17503_11_gram1690_right.bind (run row17503Orientation.signs 35 0x9062925195419231213091a890a832546054918354a165714251a94140312130612093a853a891a851a850a8439861943254918384a1a3814381a0814251a941803164502130) = box17503_11_gram1692_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x9062925195419231213091a890a832546054918354a165714251a94140312130612093a853a891a851a850a8439861943254918384a1a3814381a0814251a941803164502130 box17503_11_gram1692_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x9062925195419231213091a890a832546054918354a165714251a94140312130612093a853a891a851a850a8439861943254918384a1 box17503_11_gram1692_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x9062925195419231213091a890a832546054918354a165714251a94140312130612093a853a8 box17503_11_gram1692_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x9062925195419231213091a890a832546054918354a1 box17503_11_gram1692_run24_eq (box17503_11_gram1692_run32_eq))))

def box17503_11_gram1692 : Tree 11 := .close 35 0x9062925195419231213091a890a832546054918354a165714251a94140312130612093a853a891a851a850a8439861943254918384a1a3814381a0814251a941803164502130
private theorem box17503_11_gram1692_checked : box17503_11_gram1692.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1690_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1692_run (by decide +kernel)

def box17503_11_gram1690 : Tree 11 := .split 60 0x93a891a8a94191a83254918365714251a941612093a891a86194a9416450213091a8a941325491836571425193a891a86194a9416450213032549183657193a861944251a9416450213075a83254918387a154a1938165714251403175a853a851a850a8439887a56194918475a184a154a1a381a081a371 1 8 (187267179800668) box17503_11_gram1691 box17503_11_gram1692
private theorem box17503_11_gram1690_checked : box17503_11_gram1690.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1689_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1690_run box17503_11_gram1690_left_eq box17503_11_gram1690_right_eq box17503_11_gram1691_checked box17503_11_gram1692_checked

private def box17503_11_gram1693_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1689_right.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a882a591836571a251a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a8a941918375a893a887a554a19381a94151a851a4918484a1a381a371))).map Grid.toRows)
private def box17503_11_gram1693_run0 : Option (Grid 11) := box17503_11_gram1693_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1693_run0_eq : (box17503_11_gram1689_right.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a882a591836571a251a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a8a941918375a893a887a554a19381a94151a851a4918484a1a381a371)) = box17503_11_gram1693_run0 := by decide +kernel

private def box17503_11_gram1693_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1693_run0.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a882a591836571a251a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a8a941918375a893a887a554a1))).map Grid.toRows)
private def box17503_11_gram1693_run8 : Option (Grid 11) := box17503_11_gram1693_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1693_run8_eq : (box17503_11_gram1693_run0.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a882a591836571a251a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a8a941918375a893a887a554a1)) = box17503_11_gram1693_run8 := by decide +kernel

private def box17503_11_gram1693_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1693_run8.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a882a591836571a251a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a941))).map Grid.toRows)
private def box17503_11_gram1693_run16 : Option (Grid 11) := box17503_11_gram1693_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1693_run16_eq : (box17503_11_gram1693_run8.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a882a591836571a251a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a941)) = box17503_11_gram1693_run16 := by decide +kernel

private def box17503_11_gram1693_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1693_run16.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a882a591836571a251a94193a891a89183a94193a891a89183a94193a891a89183a941))).map Grid.toRows)
private def box17503_11_gram1693_run24 : Option (Grid 11) := box17503_11_gram1693_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1693_run24_eq : (box17503_11_gram1693_run16.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a882a591836571a251a94193a891a89183a94193a891a89183a94193a891a89183a941)) = box17503_11_gram1693_run24 := by decide +kernel

private def box17503_11_gram1693_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1693_run24.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a882a591836571a251a94193a891a89183a941))).map Grid.toRows)
private def box17503_11_gram1693_run32 : Option (Grid 11) := box17503_11_gram1693_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1693_run32_eq : (box17503_11_gram1693_run24.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a882a591836571a251a94193a891a89183a941)) = box17503_11_gram1693_run32 := by decide +kernel

private def box17503_11_gram1693_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1693_run32.bind (run row17503Orientation.signs 7 0x93a891a89183a94193a891a882a5))).map Grid.toRows)
private def box17503_11_gram1693_run40 : Option (Grid 11) := box17503_11_gram1693_run40Rows.map Grid.ofRows
private theorem box17503_11_gram1693_run40_eq : (box17503_11_gram1693_run32.bind (run row17503Orientation.signs 7 0x93a891a89183a94193a891a882a5)) = box17503_11_gram1693_run40 := by decide +kernel

private theorem box17503_11_gram1693_run : box17503_11_gram1689_right.bind (run row17503Orientation.signs 47 0x93a891a89183a94193a891a882a591836571a251a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a8a941918375a893a887a554a19381a94151a851a4918484a1a381a371) = box17503_11_gram1693_run40 :=
  run_from_eq row17503Orientation.signs 8 39 0x93a891a89183a94193a891a882a591836571a251a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a8a941918375a893a887a554a19381a94151a851a4918484a1a381a371 box17503_11_gram1693_run0_eq (run_from_eq row17503Orientation.signs 8 31 0x93a891a89183a94193a891a882a591836571a251a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a8a941918375a893a887a554a1 box17503_11_gram1693_run8_eq (run_from_eq row17503Orientation.signs 8 23 0x93a891a89183a94193a891a882a591836571a251a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a941 box17503_11_gram1693_run16_eq (run_from_eq row17503Orientation.signs 8 15 0x93a891a89183a94193a891a882a591836571a251a94193a891a89183a94193a891a89183a94193a891a89183a941 box17503_11_gram1693_run24_eq (run_from_eq row17503Orientation.signs 8 7 0x93a891a89183a94193a891a882a591836571a251a94193a891a89183a941 box17503_11_gram1693_run32_eq (box17503_11_gram1693_run40_eq)))))

private def box17503_11_gram1693_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1693_run40 0 0 1 8 (187267179800668) false).map Grid.toRows)
private def box17503_11_gram1693_left : Option (Grid 11) := box17503_11_gram1693_leftRows.map Grid.ofRows
private theorem box17503_11_gram1693_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1693_run40 0 0 1 8 (187267179800668) false = box17503_11_gram1693_left := by decide +kernel

private def box17503_11_gram1693_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1693_run40 0 0 1 8 (187267179800668) true).map Grid.toRows)
private def box17503_11_gram1693_right : Option (Grid 11) := box17503_11_gram1693_rightRows.map Grid.ofRows
private theorem box17503_11_gram1693_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1693_run40 0 0 1 8 (187267179800668) true = box17503_11_gram1693_right := by decide +kernel

private def box17503_11_gram1694_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1693_left.bind (run row17503Orientation.signs 8 0x906292516051954192312130612091a890a8619432546054918354a1657142514051a941645075a893a853a851a850a8918487a384a1a3814381a081508140818031))).map Grid.toRows)
private def box17503_11_gram1694_run0 : Option (Grid 11) := box17503_11_gram1694_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1694_run0_eq : (box17503_11_gram1693_left.bind (run row17503Orientation.signs 8 0x906292516051954192312130612091a890a8619432546054918354a1657142514051a941645075a893a853a851a850a8918487a384a1a3814381a081508140818031)) = box17503_11_gram1694_run0 := by decide +kernel

private def box17503_11_gram1694_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1694_run0.bind (run row17503Orientation.signs 8 0x906292516051954192312130612091a890a8619432546054918354a1657142514051a941645075a893a853a851a850a89184))).map Grid.toRows)
private def box17503_11_gram1694_run8 : Option (Grid 11) := box17503_11_gram1694_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1694_run8_eq : (box17503_11_gram1694_run0.bind (run row17503Orientation.signs 8 0x906292516051954192312130612091a890a8619432546054918354a1657142514051a941645075a893a853a851a850a89184)) = box17503_11_gram1694_run8 := by decide +kernel

private def box17503_11_gram1694_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1694_run8.bind (run row17503Orientation.signs 8 0x906292516051954192312130612091a890a8619432546054918354a1657142514051))).map Grid.toRows)
private def box17503_11_gram1694_run16 : Option (Grid 11) := box17503_11_gram1694_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1694_run16_eq : (box17503_11_gram1694_run8.bind (run row17503Orientation.signs 8 0x906292516051954192312130612091a890a8619432546054918354a1657142514051)) = box17503_11_gram1694_run16 := by decide +kernel

private def box17503_11_gram1694_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1694_run16.bind (run row17503Orientation.signs 8 0x906292516051954192312130612091a890a8))).map Grid.toRows)
private def box17503_11_gram1694_run24 : Option (Grid 11) := box17503_11_gram1694_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1694_run24_eq : (box17503_11_gram1694_run16.bind (run row17503Orientation.signs 8 0x906292516051954192312130612091a890a8)) = box17503_11_gram1694_run24 := by decide +kernel

private def box17503_11_gram1694_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1694_run24.bind (run row17503Orientation.signs 1 0x9062))).map Grid.toRows)
private def box17503_11_gram1694_run32 : Option (Grid 11) := box17503_11_gram1694_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1694_run32_eq : (box17503_11_gram1694_run24.bind (run row17503Orientation.signs 1 0x9062)) = box17503_11_gram1694_run32 := by decide +kernel

private theorem box17503_11_gram1694_run : box17503_11_gram1693_left.bind (run row17503Orientation.signs 33 0x906292516051954192312130612091a890a8619432546054918354a1657142514051a941645075a893a853a851a850a8918487a384a1a3814381a081508140818031) = box17503_11_gram1694_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x906292516051954192312130612091a890a8619432546054918354a1657142514051a941645075a893a853a851a850a8918487a384a1a3814381a081508140818031 box17503_11_gram1694_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x906292516051954192312130612091a890a8619432546054918354a1657142514051a941645075a893a853a851a850a89184 box17503_11_gram1694_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x906292516051954192312130612091a890a8619432546054918354a1657142514051 box17503_11_gram1694_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x906292516051954192312130612091a890a8 box17503_11_gram1694_run24_eq (box17503_11_gram1694_run32_eq))))

def box17503_11_gram1694 : Tree 11 := .close 33 0x906292516051954192312130612091a890a8619432546054918354a1657142514051a941645075a893a853a851a850a8918487a384a1a3814381a081508140818031
private theorem box17503_11_gram1694_checked : box17503_11_gram1694.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1693_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1694_run (by decide +kernel)

private def box17503_11_gram1695_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1693_right.bind (run row17503Orientation.signs 8 0xa84084304310a098409884939052438192514051a9419541215093a851a850a8928591848493918384a1a3814381a0815081a94195418031))).map Grid.toRows)
private def box17503_11_gram1695_run0 : Option (Grid 11) := box17503_11_gram1695_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1695_run0_eq : (box17503_11_gram1693_right.bind (run row17503Orientation.signs 8 0xa84084304310a098409884939052438192514051a9419541215093a851a850a8928591848493918384a1a3814381a0815081a94195418031)) = box17503_11_gram1695_run0 := by decide +kernel

private def box17503_11_gram1695_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1695_run0.bind (run row17503Orientation.signs 8 0xa84084304310a098409884939052438192514051a9419541215093a851a850a89285918484939183))).map Grid.toRows)
private def box17503_11_gram1695_run8 : Option (Grid 11) := box17503_11_gram1695_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1695_run8_eq : (box17503_11_gram1695_run0.bind (run row17503Orientation.signs 8 0xa84084304310a098409884939052438192514051a9419541215093a851a850a89285918484939183)) = box17503_11_gram1695_run8 := by decide +kernel

private def box17503_11_gram1695_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1695_run8.bind (run row17503Orientation.signs 8 0xa84084304310a098409884939052438192514051a9419541))).map Grid.toRows)
private def box17503_11_gram1695_run16 : Option (Grid 11) := box17503_11_gram1695_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1695_run16_eq : (box17503_11_gram1695_run8.bind (run row17503Orientation.signs 8 0xa84084304310a098409884939052438192514051a9419541)) = box17503_11_gram1695_run16 := by decide +kernel

private def box17503_11_gram1695_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1695_run16.bind (run row17503Orientation.signs 4 0xa84084304310a098))).map Grid.toRows)
private def box17503_11_gram1695_run24 : Option (Grid 11) := box17503_11_gram1695_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1695_run24_eq : (box17503_11_gram1695_run16.bind (run row17503Orientation.signs 4 0xa84084304310a098)) = box17503_11_gram1695_run24 := by decide +kernel

private theorem box17503_11_gram1695_run : box17503_11_gram1693_right.bind (run row17503Orientation.signs 28 0xa84084304310a098409884939052438192514051a9419541215093a851a850a8928591848493918384a1a3814381a0815081a94195418031) = box17503_11_gram1695_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0xa84084304310a098409884939052438192514051a9419541215093a851a850a8928591848493918384a1a3814381a0815081a94195418031 box17503_11_gram1695_run0_eq (run_from_eq row17503Orientation.signs 8 12 0xa84084304310a098409884939052438192514051a9419541215093a851a850a89285918484939183 box17503_11_gram1695_run8_eq (run_from_eq row17503Orientation.signs 8 4 0xa84084304310a098409884939052438192514051a9419541 box17503_11_gram1695_run16_eq (box17503_11_gram1695_run24_eq)))

def box17503_11_gram1695 : Tree 11 := .close 28 0xa84084304310a098409884939052438192514051a9419541215093a851a850a8928591848493918384a1a3814381a0815081a94195418031
private theorem box17503_11_gram1695_checked : box17503_11_gram1695.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1693_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1695_run (by decide +kernel)

def box17503_11_gram1693 : Tree 11 := .split 47 0x93a891a89183a94193a891a882a591836571a251a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a8a941918375a893a887a554a19381a94151a851a4918484a1a381a371 1 8 (187267179800668) box17503_11_gram1694 box17503_11_gram1695
private theorem box17503_11_gram1693_checked : box17503_11_gram1693.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1689_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1693_run box17503_11_gram1693_left_eq box17503_11_gram1693_right_eq box17503_11_gram1694_checked box17503_11_gram1695_checked

def box17503_11_gram1689 : Tree 11 := .split 4 0x95a851a891839031 1 10 (136994537865100) box17503_11_gram1690 box17503_11_gram1693
theorem box17503_11_gram1689_checked : box17503_11_gram1689.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1669_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1689_run box17503_11_gram1689_left_eq box17503_11_gram1689_right_eq box17503_11_gram1690_checked box17503_11_gram1693_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
