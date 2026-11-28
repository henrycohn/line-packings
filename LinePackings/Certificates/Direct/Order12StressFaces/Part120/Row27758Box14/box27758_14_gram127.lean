module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box14.Bounds

/-! # Gram checks for row 27758 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27758_14_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram103_right.bind (run row27758Orientation.signs 9 0x849040818490408182718031819380919031))).map Grid.toRows)
private def box27758_14_gram127_run0 : Option (Grid 12) := box27758_14_gram127_run0Rows.map Grid.ofRows
private theorem box27758_14_gram127_run0_eq : (box27758_14_gram103_right.bind (run row27758Orientation.signs 9 0x849040818490408182718031819380919031)) = box27758_14_gram127_run0 := by decide +kernel

private theorem box27758_14_gram127_run : box27758_14_gram103_right.bind (run row27758Orientation.signs 9 0x849040818490408182718031819380919031) = box27758_14_gram127_run0 :=
  box27758_14_gram127_run0_eq

private def box27758_14_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_14_gram127_run0 0 0 4 6 (-98946982422611) false).map Grid.toRows)
private def box27758_14_gram127_left : Option (Grid 12) := box27758_14_gram127_leftRows.map Grid.ofRows
private theorem box27758_14_gram127_left_eq : splitChild? row27758Orientation.signs box27758_14_gram127_run0 0 0 4 6 (-98946982422611) false = box27758_14_gram127_left := by decide +kernel

private def box27758_14_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_14_gram127_run0 0 0 4 6 (-98946982422611) true).map Grid.toRows)
private def box27758_14_gram127_right : Option (Grid 12) := box27758_14_gram127_rightRows.map Grid.ofRows
private theorem box27758_14_gram127_right_eq : splitChild? row27758Orientation.signs box27758_14_gram127_run0 0 0 4 6 (-98946982422611) true = box27758_14_gram127_right := by decide +kernel

private theorem box27758_14_gram128_run : box27758_14_gram127_left.bind (run row27758Orientation.signs 0 0x0) = box27758_14_gram127_left :=
  run_from_zero row27758Orientation.signs 0 box27758_14_gram127_left

private def box27758_14_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_14_gram127_left 0 0 1 9 (190297577323193) false).map Grid.toRows)
private def box27758_14_gram128_left : Option (Grid 12) := box27758_14_gram128_leftRows.map Grid.ofRows
private theorem box27758_14_gram128_left_eq : splitChild? row27758Orientation.signs box27758_14_gram127_left 0 0 1 9 (190297577323193) false = box27758_14_gram128_left := by decide +kernel

private def box27758_14_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_14_gram127_left 0 0 1 9 (190297577323193) true).map Grid.toRows)
private def box27758_14_gram128_right : Option (Grid 12) := box27758_14_gram128_rightRows.map Grid.ofRows
private theorem box27758_14_gram128_right_eq : splitChild? row27758Orientation.signs box27758_14_gram127_left 0 0 1 9 (190297577323193) true = box27758_14_gram128_right := by decide +kernel

private def box27758_14_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram128_left.bind (run row27758Orientation.signs 12 0x854153418490216060944381408180316194819343919031))).map Grid.toRows)
private def box27758_14_gram129_run0 : Option (Grid 12) := box27758_14_gram129_run0Rows.map Grid.ofRows
private theorem box27758_14_gram129_run0_eq : (box27758_14_gram128_left.bind (run row27758Orientation.signs 12 0x854153418490216060944381408180316194819343919031)) = box27758_14_gram129_run0 := by decide +kernel

private theorem box27758_14_gram129_run : box27758_14_gram128_left.bind (run row27758Orientation.signs 12 0x854153418490216060944381408180316194819343919031) = box27758_14_gram129_run0 :=
  box27758_14_gram129_run0_eq

private def box27758_14_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_14_gram129_run0 0 0 4 6 (-109985226354601) false).map Grid.toRows)
private def box27758_14_gram129_left : Option (Grid 12) := box27758_14_gram129_leftRows.map Grid.ofRows
private theorem box27758_14_gram129_left_eq : splitChild? row27758Orientation.signs box27758_14_gram129_run0 0 0 4 6 (-109985226354601) false = box27758_14_gram129_left := by decide +kernel

private def box27758_14_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_14_gram129_run0 0 0 4 6 (-109985226354601) true).map Grid.toRows)
private def box27758_14_gram129_right : Option (Grid 12) := box27758_14_gram129_rightRows.map Grid.ofRows
private theorem box27758_14_gram129_right_eq : splitChild? row27758Orientation.signs box27758_14_gram129_run0 0 0 4 6 (-109985226354601) true = box27758_14_gram129_right := by decide +kernel

private def box27758_14_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram129_left.bind (run row27758Orientation.signs 9 0xb398b9848261218082612180826186416194))).map Grid.toRows)
private def box27758_14_gram130_run0 : Option (Grid 12) := box27758_14_gram130_run0Rows.map Grid.ofRows
private theorem box27758_14_gram130_run0_eq : (box27758_14_gram129_left.bind (run row27758Orientation.signs 9 0xb398b9848261218082612180826186416194)) = box27758_14_gram130_run0 := by decide +kernel

private theorem box27758_14_gram130_run : box27758_14_gram129_left.bind (run row27758Orientation.signs 9 0xb398b9848261218082612180826186416194) = box27758_14_gram130_run0 :=
  box27758_14_gram130_run0_eq

private def box27758_14_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_14_gram130_run0 0 0 1 9 (180781655113537) false).map Grid.toRows)
private def box27758_14_gram130_left : Option (Grid 12) := box27758_14_gram130_leftRows.map Grid.ofRows
private theorem box27758_14_gram130_left_eq : splitChild? row27758Orientation.signs box27758_14_gram130_run0 0 0 1 9 (180781655113537) false = box27758_14_gram130_left := by decide +kernel

private def box27758_14_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_14_gram130_run0 0 0 1 9 (180781655113537) true).map Grid.toRows)
private def box27758_14_gram130_right : Option (Grid 12) := box27758_14_gram130_rightRows.map Grid.ofRows
private theorem box27758_14_gram130_right_eq : splitChild? row27758Orientation.signs box27758_14_gram130_run0 0 0 1 9 (180781655113537) true = box27758_14_gram130_right := by decide +kernel

private def box27758_14_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram130_left.bind (run row27758Orientation.signs 17 0x85bab563b671a861a841864185415341b1a5a465a165659463946194819343919541))).map Grid.toRows)
private def box27758_14_gram131_run0 : Option (Grid 12) := box27758_14_gram131_run0Rows.map Grid.ofRows
private theorem box27758_14_gram131_run0_eq : (box27758_14_gram130_left.bind (run row27758Orientation.signs 17 0x85bab563b671a861a841864185415341b1a5a465a165659463946194819343919541)) = box27758_14_gram131_run0 := by decide +kernel

private theorem box27758_14_gram131_run : box27758_14_gram130_left.bind (run row27758Orientation.signs 17 0x85bab563b671a861a841864185415341b1a5a465a165659463946194819343919541) = box27758_14_gram131_run0 :=
  box27758_14_gram131_run0_eq

def box27758_14_gram131 : Tree 12 := .close 17 0x85bab563b671a861a841864185415341b1a5a465a165659463946194819343919541
private theorem box27758_14_gram131_checked : box27758_14_gram131.checkToFrom row27758Orientation.signs (fun _ => false) box27758_14_gram130_left = true :=
  Tree.checkToFrom_close_eq box27758_14_gram131_run (by decide +kernel)

private def box27758_14_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram130_right.bind (run row27758Orientation.signs 15 0x61a5a18282a1a281a261826186412180a165659461948193809395419031))).map Grid.toRows)
private def box27758_14_gram132_run0 : Option (Grid 12) := box27758_14_gram132_run0Rows.map Grid.ofRows
private theorem box27758_14_gram132_run0_eq : (box27758_14_gram130_right.bind (run row27758Orientation.signs 15 0x61a5a18282a1a281a261826186412180a165659461948193809395419031)) = box27758_14_gram132_run0 := by decide +kernel

private theorem box27758_14_gram132_run : box27758_14_gram130_right.bind (run row27758Orientation.signs 15 0x61a5a18282a1a281a261826186412180a165659461948193809395419031) = box27758_14_gram132_run0 :=
  box27758_14_gram132_run0_eq

def box27758_14_gram132 : Tree 12 := .close 15 0x61a5a18282a1a281a261826186412180a165659461948193809395419031
private theorem box27758_14_gram132_checked : box27758_14_gram132.checkToFrom row27758Orientation.signs (fun _ => false) box27758_14_gram130_right = true :=
  Tree.checkToFrom_close_eq box27758_14_gram132_run (by decide +kernel)

def box27758_14_gram130 : Tree 12 := .split 9 0xb398b9848261218082612180826186416194 1 9 (180781655113537) box27758_14_gram131 box27758_14_gram132
private theorem box27758_14_gram130_checked : box27758_14_gram130.checkToFrom row27758Orientation.signs (fun _ => false) box27758_14_gram129_left = true :=
  Tree.checkToFrom_split_eq box27758_14_gram130_run box27758_14_gram130_left_eq box27758_14_gram130_right_eq box27758_14_gram131_checked box27758_14_gram132_checked

private def box27758_14_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram129_right.bind (run row27758Orientation.signs 22 0x85bab563b6a8b398b984a861a821b480b698a165b082a2618261864165412180a16563946194618482618641))).map Grid.toRows)
private def box27758_14_gram133_run0 : Option (Grid 12) := box27758_14_gram133_run0Rows.map Grid.ofRows
private theorem box27758_14_gram133_run0_eq : (box27758_14_gram129_right.bind (run row27758Orientation.signs 22 0x85bab563b6a8b398b984a861a821b480b698a165b082a2618261864165412180a16563946194618482618641)) = box27758_14_gram133_run0 := by decide +kernel

private theorem box27758_14_gram133_run : box27758_14_gram129_right.bind (run row27758Orientation.signs 22 0x85bab563b6a8b398b984a861a821b480b698a165b082a2618261864165412180a16563946194618482618641) = box27758_14_gram133_run0 :=
  box27758_14_gram133_run0_eq

def box27758_14_gram133 : Tree 12 := .close 22 0x85bab563b6a8b398b984a861a821b480b698a165b082a2618261864165412180a16563946194618482618641
private theorem box27758_14_gram133_checked : box27758_14_gram133.checkToFrom row27758Orientation.signs (fun _ => false) box27758_14_gram129_right = true :=
  Tree.checkToFrom_close_eq box27758_14_gram133_run (by decide +kernel)

def box27758_14_gram129 : Tree 12 := .split 12 0x854153418490216060944381408180316194819343919031 4 6 (-109985226354601) box27758_14_gram130 box27758_14_gram133
private theorem box27758_14_gram129_checked : box27758_14_gram129.checkToFrom row27758Orientation.signs (fun _ => false) box27758_14_gram128_left = true :=
  Tree.checkToFrom_split_eq box27758_14_gram129_run box27758_14_gram129_left_eq box27758_14_gram129_right_eq box27758_14_gram130_checked box27758_14_gram133_checked

private def box27758_14_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram128_right.bind (run row27758Orientation.signs 32 0x8154845185ba8154b5935381a821b980218085bab398b593b083b082a26182618231a821b98021803210b398b287b083b082a261826182318721b98021803210b398b287b984b083b0828761826182317621b48021803210b398b287b98461848764b083b082826182317621b48021803210b398a165b9846593b083b082826153412180826184902180216086406094618460848264438142814081864185418031849042606594619460948264819380938643439195419031))).map Grid.toRows)
private def box27758_14_gram134_run0 : Option (Grid 12) := box27758_14_gram134_run0Rows.map Grid.ofRows
private theorem box27758_14_gram134_run0_eq : (box27758_14_gram128_right.bind (run row27758Orientation.signs 32 0x8154845185ba8154b5935381a821b980218085bab398b593b083b082a26182618231a821b98021803210b398b287b083b082a261826182318721b98021803210b398b287b984b083b0828761826182317621b48021803210b398b287b98461848764b083b082826182317621b48021803210b398a165b9846593b083b082826153412180826184902180216086406094618460848264438142814081864185418031849042606594619460948264819380938643439195419031)) = box27758_14_gram134_run0 := by decide +kernel

private def box27758_14_gram134_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram134_run0.bind (run row27758Orientation.signs 32 0x8154845185ba8154b5935381a821b980218085bab398b593b083b082a26182618231a821b98021803210b398b287b083b082a261826182318721b98021803210b398b287b984b083b0828761826182317621b48021803210b398b287b98461848764b083b082826182317621b48021803210b398a165b9846593))).map Grid.toRows)
private def box27758_14_gram134_run32 : Option (Grid 12) := box27758_14_gram134_run32Rows.map Grid.ofRows
private theorem box27758_14_gram134_run32_eq : (box27758_14_gram134_run0.bind (run row27758Orientation.signs 32 0x8154845185ba8154b5935381a821b980218085bab398b593b083b082a26182618231a821b98021803210b398b287b083b082a261826182318721b98021803210b398b287b984b083b0828761826182317621b48021803210b398b287b98461848764b083b082826182317621b48021803210b398a165b9846593)) = box27758_14_gram134_run32 := by decide +kernel

private def box27758_14_gram134_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram134_run32.bind (run row27758Orientation.signs 29 0x8154845185ba8154b5935381a821b980218085bab398b593b083b082a26182618231a821b98021803210b398b287b083b082a261826182318721))).map Grid.toRows)
private def box27758_14_gram134_run64 : Option (Grid 12) := box27758_14_gram134_run64Rows.map Grid.ofRows
private theorem box27758_14_gram134_run64_eq : (box27758_14_gram134_run32.bind (run row27758Orientation.signs 29 0x8154845185ba8154b5935381a821b980218085bab398b593b083b082a26182618231a821b98021803210b398b287b083b082a261826182318721)) = box27758_14_gram134_run64 := by decide +kernel

private theorem box27758_14_gram134_run : box27758_14_gram128_right.bind (run row27758Orientation.signs 93 0x8154845185ba8154b5935381a821b980218085bab398b593b083b082a26182618231a821b98021803210b398b287b083b082a261826182318721b98021803210b398b287b984b083b0828761826182317621b48021803210b398b287b98461848764b083b082826182317621b48021803210b398a165b9846593b083b082826153412180826184902180216086406094618460848264438142814081864185418031849042606594619460948264819380938643439195419031) = box27758_14_gram134_run64 :=
  run_from_eq row27758Orientation.signs 32 61 0x8154845185ba8154b5935381a821b980218085bab398b593b083b082a26182618231a821b98021803210b398b287b083b082a261826182318721b98021803210b398b287b984b083b0828761826182317621b48021803210b398b287b98461848764b083b082826182317621b48021803210b398a165b9846593b083b082826153412180826184902180216086406094618460848264438142814081864185418031849042606594619460948264819380938643439195419031 box27758_14_gram134_run0_eq (run_from_eq row27758Orientation.signs 32 29 0x8154845185ba8154b5935381a821b980218085bab398b593b083b082a26182618231a821b98021803210b398b287b083b082a261826182318721b98021803210b398b287b984b083b0828761826182317621b48021803210b398b287b98461848764b083b082826182317621b48021803210b398a165b9846593 box27758_14_gram134_run32_eq (box27758_14_gram134_run64_eq))

def box27758_14_gram134 : Tree 12 := .close 93 0x8154845185ba8154b5935381a821b980218085bab398b593b083b082a26182618231a821b98021803210b398b287b083b082a261826182318721b98021803210b398b287b984b083b0828761826182317621b48021803210b398b287b98461848764b083b082826182317621b48021803210b398a165b9846593b083b082826153412180826184902180216086406094618460848264438142814081864185418031849042606594619460948264819380938643439195419031
private theorem box27758_14_gram134_checked : box27758_14_gram134.checkToFrom row27758Orientation.signs (fun _ => false) box27758_14_gram128_right = true :=
  Tree.checkToFrom_close_eq box27758_14_gram134_run (by decide +kernel)

def box27758_14_gram128 : Tree 12 := .split 0 0x0 1 9 (190297577323193) box27758_14_gram129 box27758_14_gram134
private theorem box27758_14_gram128_checked : box27758_14_gram128.checkToFrom row27758Orientation.signs (fun _ => false) box27758_14_gram127_left = true :=
  Tree.checkToFrom_split_eq box27758_14_gram128_run box27758_14_gram128_left_eq box27758_14_gram128_right_eq box27758_14_gram129_checked box27758_14_gram134_checked

private def box27758_14_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram127_right.bind (run row27758Orientation.signs 3 0x864143966194))).map Grid.toRows)
private def box27758_14_gram135_run0 : Option (Grid 12) := box27758_14_gram135_run0Rows.map Grid.ofRows
private theorem box27758_14_gram135_run0_eq : (box27758_14_gram127_right.bind (run row27758Orientation.signs 3 0x864143966194)) = box27758_14_gram135_run0 := by decide +kernel

private theorem box27758_14_gram135_run : box27758_14_gram127_right.bind (run row27758Orientation.signs 3 0x864143966194) = box27758_14_gram135_run0 :=
  box27758_14_gram135_run0_eq

private def box27758_14_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_14_gram135_run0 0 0 1 9 (190297577323193) false).map Grid.toRows)
private def box27758_14_gram135_left : Option (Grid 12) := box27758_14_gram135_leftRows.map Grid.ofRows
private theorem box27758_14_gram135_left_eq : splitChild? row27758Orientation.signs box27758_14_gram135_run0 0 0 1 9 (190297577323193) false = box27758_14_gram135_left := by decide +kernel

private def box27758_14_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_14_gram135_run0 0 0 1 9 (190297577323193) true).map Grid.toRows)
private def box27758_14_gram135_right : Option (Grid 12) := box27758_14_gram135_rightRows.map Grid.ofRows
private theorem box27758_14_gram135_right_eq : splitChild? row27758Orientation.signs box27758_14_gram135_run0 0 0 1 9 (190297577323193) true = box27758_14_gram135_right := by decide +kernel

private def box27758_14_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram135_left.bind (run row27758Orientation.signs 32 0x605465a364a35043a38282a1a481a2815081a361a261826132615061a4516541534121808640321085a661a5a1656394609461846593a182a352a38143814081a861a2618261526165415341a82184902180864032104396a165639460946184608465934081a26182618641654153418031849021604396a1656394609461846084659381938093439195419031))).map Grid.toRows)
private def box27758_14_gram136_run0 : Option (Grid 12) := box27758_14_gram136_run0Rows.map Grid.ofRows
private theorem box27758_14_gram136_run0_eq : (box27758_14_gram135_left.bind (run row27758Orientation.signs 32 0x605465a364a35043a38282a1a481a2815081a361a261826132615061a4516541534121808640321085a661a5a1656394609461846593a182a352a38143814081a861a2618261526165415341a82184902180864032104396a165639460946184608465934081a26182618641654153418031849021604396a1656394609461846084659381938093439195419031)) = box27758_14_gram136_run0 := by decide +kernel

private def box27758_14_gram136_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram136_run0.bind (run row27758Orientation.signs 32 0x605465a364a35043a38282a1a481a2815081a361a261826132615061a4516541534121808640321085a661a5a1656394609461846593a182a352a38143814081a861a2618261526165415341a821))).map Grid.toRows)
private def box27758_14_gram136_run32 : Option (Grid 12) := box27758_14_gram136_run32Rows.map Grid.ofRows
private theorem box27758_14_gram136_run32_eq : (box27758_14_gram136_run0.bind (run row27758Orientation.signs 32 0x605465a364a35043a38282a1a481a2815081a361a261826132615061a4516541534121808640321085a661a5a1656394609461846593a182a352a38143814081a861a2618261526165415341a821)) = box27758_14_gram136_run32 := by decide +kernel

private def box27758_14_gram136_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram136_run32.bind (run row27758Orientation.signs 7 0x605465a364a35043a38282a1a481))).map Grid.toRows)
private def box27758_14_gram136_run64 : Option (Grid 12) := box27758_14_gram136_run64Rows.map Grid.ofRows
private theorem box27758_14_gram136_run64_eq : (box27758_14_gram136_run32.bind (run row27758Orientation.signs 7 0x605465a364a35043a38282a1a481)) = box27758_14_gram136_run64 := by decide +kernel

private theorem box27758_14_gram136_run : box27758_14_gram135_left.bind (run row27758Orientation.signs 71 0x605465a364a35043a38282a1a481a2815081a361a261826132615061a4516541534121808640321085a661a5a1656394609461846593a182a352a38143814081a861a2618261526165415341a82184902180864032104396a165639460946184608465934081a26182618641654153418031849021604396a1656394609461846084659381938093439195419031) = box27758_14_gram136_run64 :=
  run_from_eq row27758Orientation.signs 32 39 0x605465a364a35043a38282a1a481a2815081a361a261826132615061a4516541534121808640321085a661a5a1656394609461846593a182a352a38143814081a861a2618261526165415341a82184902180864032104396a165639460946184608465934081a26182618641654153418031849021604396a1656394609461846084659381938093439195419031 box27758_14_gram136_run0_eq (run_from_eq row27758Orientation.signs 32 7 0x605465a364a35043a38282a1a481a2815081a361a261826132615061a4516541534121808640321085a661a5a1656394609461846593a182a352a38143814081a861a2618261526165415341a821 box27758_14_gram136_run32_eq (box27758_14_gram136_run64_eq))

def box27758_14_gram136 : Tree 12 := .close 71 0x605465a364a35043a38282a1a481a2815081a361a261826132615061a4516541534121808640321085a661a5a1656394609461846593a182a352a38143814081a861a2618261526165415341a82184902180864032104396a165639460946184608465934081a26182618641654153418031849021604396a1656394609461846084659381938093439195419031
private theorem box27758_14_gram136_checked : box27758_14_gram136.checkToFrom row27758Orientation.signs (fun _ => false) box27758_14_gram135_left = true :=
  Tree.checkToFrom_close_eq box27758_14_gram136_run (by decide +kernel)

private def box27758_14_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram135_right.bind (run row27758Orientation.signs 13 0x6194618484936493819391434361634143966394619461844391))).map Grid.toRows)
private def box27758_14_gram137_run0 : Option (Grid 12) := box27758_14_gram137_run0Rows.map Grid.ofRows
private theorem box27758_14_gram137_run0_eq : (box27758_14_gram135_right.bind (run row27758Orientation.signs 13 0x6194618484936493819391434361634143966394619461844391)) = box27758_14_gram137_run0 := by decide +kernel

private theorem box27758_14_gram137_run : box27758_14_gram135_right.bind (run row27758Orientation.signs 13 0x6194618484936493819391434361634143966394619461844391) = box27758_14_gram137_run0 :=
  box27758_14_gram137_run0_eq

def box27758_14_gram137 : Tree 12 := .close 13 0x6194618484936493819391434361634143966394619461844391
private theorem box27758_14_gram137_checked : box27758_14_gram137.checkToFrom row27758Orientation.signs (fun _ => false) box27758_14_gram135_right = true :=
  Tree.checkToFrom_close_eq box27758_14_gram137_run (by decide +kernel)

def box27758_14_gram135 : Tree 12 := .split 3 0x864143966194 1 9 (190297577323193) box27758_14_gram136 box27758_14_gram137
private theorem box27758_14_gram135_checked : box27758_14_gram135.checkToFrom row27758Orientation.signs (fun _ => false) box27758_14_gram127_right = true :=
  Tree.checkToFrom_split_eq box27758_14_gram135_run box27758_14_gram135_left_eq box27758_14_gram135_right_eq box27758_14_gram136_checked box27758_14_gram137_checked

def box27758_14_gram127 : Tree 12 := .split 9 0x849040818490408182718031819380919031 4 6 (-98946982422611) box27758_14_gram128 box27758_14_gram135
theorem box27758_14_gram127_checked : box27758_14_gram127.checkToFrom row27758Orientation.signs (fun _ => false) box27758_14_gram103_right = true :=
  Tree.checkToFrom_split_eq box27758_14_gram127_run box27758_14_gram127_left_eq box27758_14_gram127_right_eq box27758_14_gram128_checked box27758_14_gram135_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
