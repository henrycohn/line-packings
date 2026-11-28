module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30555Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30555Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30555 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30555_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30555Pattern row30555Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box30555_7_start : Option (Grid 12) := box30555_7_startRows.map Grid.ofRows
private theorem box30555_7_start_eq : (some (angleStart row30555Pattern row30555Cuts (209329421742506, 209698857649439))) = box30555_7_start := by decide +kernel

private def box30555_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30555_7_start.bind (run row30555Orientation.signs 32 0xb983978387b286b2712063b7b382b082b372607282b03260b52050b832b79875a194807387b270b260b2b382b082b072706282b03260706360b2b082b5728762b0623280))).map Grid.toRows)
private def box30555_7_gram0_run0 : Option (Grid 12) := box30555_7_gram0_run0Rows.map Grid.ofRows
private theorem box30555_7_gram0_run0_eq : (box30555_7_start.bind (run row30555Orientation.signs 32 0xb983978387b286b2712063b7b382b082b372607282b03260b52050b832b79875a194807387b270b260b2b382b082b072706282b03260706360b2b082b5728762b0623280)) = box30555_7_gram0_run0 := by decide +kernel

private def box30555_7_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30555_7_gram0_run0.bind (run row30555Orientation.signs 2 0xb9839783))).map Grid.toRows)
private def box30555_7_gram0_run32 : Option (Grid 12) := box30555_7_gram0_run32Rows.map Grid.ofRows
private theorem box30555_7_gram0_run32_eq : (box30555_7_gram0_run0.bind (run row30555Orientation.signs 2 0xb9839783)) = box30555_7_gram0_run32 := by decide +kernel

private theorem box30555_7_gram0_run : box30555_7_start.bind (run row30555Orientation.signs 34 0xb983978387b286b2712063b7b382b082b372607282b03260b52050b832b79875a194807387b270b260b2b382b082b072706282b03260706360b2b082b5728762b0623280) = box30555_7_gram0_run32 :=
  run_from_eq row30555Orientation.signs 32 2 0xb983978387b286b2712063b7b382b082b372607282b03260b52050b832b79875a194807387b270b260b2b382b082b072706282b03260706360b2b082b5728762b0623280 box30555_7_gram0_run0_eq (box30555_7_gram0_run32_eq)

private def box30555_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30555Orientation.signs box30555_7_gram0_run32 0 0 5 11 (93907589250346) false).map Grid.toRows)
private def box30555_7_gram0_left : Option (Grid 12) := box30555_7_gram0_leftRows.map Grid.ofRows
private theorem box30555_7_gram0_left_eq : splitChild? row30555Orientation.signs box30555_7_gram0_run32 0 0 5 11 (93907589250346) false = box30555_7_gram0_left := by decide +kernel

private def box30555_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30555Orientation.signs box30555_7_gram0_run32 0 0 5 11 (93907589250346) true).map Grid.toRows)
private def box30555_7_gram0_right : Option (Grid 12) := box30555_7_gram0_rightRows.map Grid.ofRows
private theorem box30555_7_gram0_right_eq : splitChild? row30555Orientation.signs box30555_7_gram0_run32 0 0 5 11 (93907589250346) true = box30555_7_gram0_right := by decide +kernel

private def box30555_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30555_7_gram0_left.bind (run row30555Orientation.signs 12 0x7194a174b120712094a7a5979783215065b7987575b250b2))).map Grid.toRows)
private def box30555_7_gram1_run0 : Option (Grid 12) := box30555_7_gram1_run0Rows.map Grid.ofRows
private theorem box30555_7_gram1_run0_eq : (box30555_7_gram0_left.bind (run row30555Orientation.signs 12 0x7194a174b120712094a7a5979783215065b7987575b250b2)) = box30555_7_gram1_run0 := by decide +kernel

private theorem box30555_7_gram1_run : box30555_7_gram0_left.bind (run row30555Orientation.signs 12 0x7194a174b120712094a7a5979783215065b7987575b250b2) = box30555_7_gram1_run0 :=
  box30555_7_gram1_run0_eq

private def box30555_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30555Orientation.signs box30555_7_gram1_run0 0 0 5 11 (61891980601974) false).map Grid.toRows)
private def box30555_7_gram1_left : Option (Grid 12) := box30555_7_gram1_leftRows.map Grid.ofRows
private theorem box30555_7_gram1_left_eq : splitChild? row30555Orientation.signs box30555_7_gram1_run0 0 0 5 11 (61891980601974) false = box30555_7_gram1_left := by decide +kernel

private def box30555_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30555Orientation.signs box30555_7_gram1_run0 0 0 5 11 (61891980601974) true).map Grid.toRows)
private def box30555_7_gram1_right : Option (Grid 12) := box30555_7_gram1_rightRows.map Grid.ofRows
private theorem box30555_7_gram1_right_eq : splitChild? row30555Orientation.signs box30555_7_gram1_run0 0 0 5 11 (61891980601974) true = box30555_7_gram1_right := by decide +kernel

private def box30555_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30555_7_gram1_left.bind (run row30555Orientation.signs 32 0x917671a561a571959675a175a5b4a1b491b461a3978398b265b254b2b152ba4296a1a3916371a3614251b941b541316042b971a961a994a754a7a597a2b674b592b59185ba75b9759675a1b4978381637562615254714251983131606150215054a7a59781b5ba75a26575b265b250b2b1526152))).map Grid.toRows)
private def box30555_7_gram2_run0 : Option (Grid 12) := box30555_7_gram2_run0Rows.map Grid.ofRows
private theorem box30555_7_gram2_run0_eq : (box30555_7_gram1_left.bind (run row30555Orientation.signs 32 0x917671a561a571959675a175a5b4a1b491b461a3978398b265b254b2b152ba4296a1a3916371a3614251b941b541316042b971a961a994a754a7a597a2b674b592b59185ba75b9759675a1b4978381637562615254714251983131606150215054a7a59781b5ba75a26575b265b250b2b1526152)) = box30555_7_gram2_run0 := by decide +kernel

private def box30555_7_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30555_7_gram2_run0.bind (run row30555Orientation.signs 26 0x917671a561a571959675a175a5b4a1b491b461a3978398b265b254b2b152ba4296a1a3916371a3614251b941b541316042b971a9))).map Grid.toRows)
private def box30555_7_gram2_run32 : Option (Grid 12) := box30555_7_gram2_run32Rows.map Grid.ofRows
private theorem box30555_7_gram2_run32_eq : (box30555_7_gram2_run0.bind (run row30555Orientation.signs 26 0x917671a561a571959675a175a5b4a1b491b461a3978398b265b254b2b152ba4296a1a3916371a3614251b941b541316042b971a9)) = box30555_7_gram2_run32 := by decide +kernel

private theorem box30555_7_gram2_run : box30555_7_gram1_left.bind (run row30555Orientation.signs 58 0x917671a561a571959675a175a5b4a1b491b461a3978398b265b254b2b152ba4296a1a3916371a3614251b941b541316042b971a961a994a754a7a597a2b674b592b59185ba75b9759675a1b4978381637562615254714251983131606150215054a7a59781b5ba75a26575b265b250b2b1526152) = box30555_7_gram2_run32 :=
  run_from_eq row30555Orientation.signs 32 26 0x917671a561a571959675a175a5b4a1b491b461a3978398b265b254b2b152ba4296a1a3916371a3614251b941b541316042b971a961a994a754a7a597a2b674b592b59185ba75b9759675a1b4978381637562615254714251983131606150215054a7a59781b5ba75a26575b265b250b2b1526152 box30555_7_gram2_run0_eq (box30555_7_gram2_run32_eq)

def box30555_7_gram2 : Tree 12 := .close 58 0x917671a561a571959675a175a5b4a1b491b461a3978398b265b254b2b152ba4296a1a3916371a3614251b941b541316042b971a961a994a754a7a597a2b674b592b59185ba75b9759675a1b4978381637562615254714251983131606150215054a7a59781b5ba75a26575b265b250b2b1526152
private theorem box30555_7_gram2_checked : box30555_7_gram2.checkToFrom row30555Orientation.signs (fun _ => false) box30555_7_gram1_left = true :=
  Tree.checkToFrom_close_eq box30555_7_gram2_run (by decide +kernel)

private def box30555_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30555_7_gram1_right.bind (run row30555Orientation.signs 32 0x98b754a7a597a175b1947194a5749783547198b794a754a7a59791757194978398b794a791757194978398b794a7917571949783756298b7b985b97575b265b2))).map Grid.toRows)
private def box30555_7_gram3_run0 : Option (Grid 12) := box30555_7_gram3_run0Rows.map Grid.ofRows
private theorem box30555_7_gram3_run0_eq : (box30555_7_gram1_right.bind (run row30555Orientation.signs 32 0x98b754a7a597a175b1947194a5749783547198b794a754a7a59791757194978398b794a791757194978398b794a7917571949783756298b7b985b97575b265b2)) = box30555_7_gram3_run0 := by decide +kernel

private theorem box30555_7_gram3_run : box30555_7_gram1_right.bind (run row30555Orientation.signs 32 0x98b754a7a597a175b1947194a5749783547198b794a754a7a59791757194978398b794a791757194978398b794a7917571949783756298b7b985b97575b265b2) = box30555_7_gram3_run0 :=
  box30555_7_gram3_run0_eq

private def box30555_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30555Orientation.signs box30555_7_gram3_run0 0 0 5 11 (77899784926160) false).map Grid.toRows)
private def box30555_7_gram3_left : Option (Grid 12) := box30555_7_gram3_leftRows.map Grid.ofRows
private theorem box30555_7_gram3_left_eq : splitChild? row30555Orientation.signs box30555_7_gram3_run0 0 0 5 11 (77899784926160) false = box30555_7_gram3_left := by decide +kernel

private def box30555_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30555Orientation.signs box30555_7_gram3_run0 0 0 5 11 (77899784926160) true).map Grid.toRows)
private def box30555_7_gram3_right : Option (Grid 12) := box30555_7_gram3_rightRows.map Grid.ofRows
private theorem box30555_7_gram3_right_eq : splitChild? row30555Orientation.signs box30555_7_gram3_run0 0 0 5 11 (77899784926160) true = box30555_7_gram3_right := by decide +kernel

private def box30555_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30555_7_gram3_left.bind (run row30555Orientation.signs 12 0xb54154a7a597a7b674b5ba75a574978375b2b1525471ba41))).map Grid.toRows)
private def box30555_7_gram4_run0 : Option (Grid 12) := box30555_7_gram4_run0Rows.map Grid.ofRows
private theorem box30555_7_gram4_run0_eq : (box30555_7_gram3_left.bind (run row30555Orientation.signs 12 0xb54154a7a597a7b674b5ba75a574978375b2b1525471ba41)) = box30555_7_gram4_run0 := by decide +kernel

private theorem box30555_7_gram4_run : box30555_7_gram3_left.bind (run row30555Orientation.signs 12 0xb54154a7a597a7b674b5ba75a574978375b2b1525471ba41) = box30555_7_gram4_run0 :=
  box30555_7_gram4_run0_eq

def box30555_7_gram4 : Tree 12 := .close 12 0xb54154a7a597a7b674b5ba75a574978375b2b1525471ba41
private theorem box30555_7_gram4_checked : box30555_7_gram4.checkToFrom row30555Orientation.signs (fun _ => false) box30555_7_gram3_left = true :=
  Tree.checkToFrom_close_eq box30555_7_gram4_run (by decide +kernel)

private def box30555_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30555_7_gram3_right.bind (run row30555Orientation.signs 11 0xb0544051504154a7a59774b540b5a76575b265b250b2))).map Grid.toRows)
private def box30555_7_gram5_run0 : Option (Grid 12) := box30555_7_gram5_run0Rows.map Grid.ofRows
private theorem box30555_7_gram5_run0_eq : (box30555_7_gram3_right.bind (run row30555Orientation.signs 11 0xb0544051504154a7a59774b540b5a76575b265b250b2)) = box30555_7_gram5_run0 := by decide +kernel

private theorem box30555_7_gram5_run : box30555_7_gram3_right.bind (run row30555Orientation.signs 11 0xb0544051504154a7a59774b540b5a76575b265b250b2) = box30555_7_gram5_run0 :=
  box30555_7_gram5_run0_eq

def box30555_7_gram5 : Tree 12 := .close 11 0xb0544051504154a7a59774b540b5a76575b265b250b2
private theorem box30555_7_gram5_checked : box30555_7_gram5.checkToFrom row30555Orientation.signs (fun _ => false) box30555_7_gram3_right = true :=
  Tree.checkToFrom_close_eq box30555_7_gram5_run (by decide +kernel)

def box30555_7_gram3 : Tree 12 := .split 32 0x98b754a7a597a175b1947194a5749783547198b794a754a7a59791757194978398b794a791757194978398b794a7917571949783756298b7b985b97575b265b2 5 11 (77899784926160) box30555_7_gram4 box30555_7_gram5
private theorem box30555_7_gram3_checked : box30555_7_gram3.checkToFrom row30555Orientation.signs (fun _ => false) box30555_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box30555_7_gram3_run box30555_7_gram3_left_eq box30555_7_gram3_right_eq box30555_7_gram4_checked box30555_7_gram5_checked

def box30555_7_gram1 : Tree 12 := .split 12 0x7194a174b120712094a7a5979783215065b7987575b250b2 5 11 (61891980601974) box30555_7_gram2 box30555_7_gram3
private theorem box30555_7_gram1_checked : box30555_7_gram1.checkToFrom row30555Orientation.signs (fun _ => false) box30555_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box30555_7_gram1_run box30555_7_gram1_left_eq box30555_7_gram1_right_eq box30555_7_gram2_checked box30555_7_gram3_checked

private def box30555_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30555_7_gram0_right.bind (run row30555Orientation.signs 32 0x61a950b89185a1b481638063985360b2b051316053b961a996b7ba97b59781b5b985b18591856175b194a174816360b2b0513160712061a996b7b59781b5b9859185b194a174816370b2b0513160712075b921b950b8b59781b5b985918561b4b19481633160b12075b921b992b7b59781b5b9859185b9756475617561b4b194816354713160b120712075b954b921b992b7b59781b5b9859185647561b4b194816354713160b120712075b921b992b7b59781b5b985b9756475617561b4b194613254713160b120712075b954b921b992b7b597b985b975647561b4b1945471b120712075b921b992b7b597b197b9856475b19431907120b597b9857194215394a7b5975497b98597839853615253b8b597b985b97565b250b2))).map Grid.toRows)
private def box30555_7_gram6_run0 : Option (Grid 12) := box30555_7_gram6_run0Rows.map Grid.ofRows
private theorem box30555_7_gram6_run0_eq : (box30555_7_gram0_right.bind (run row30555Orientation.signs 32 0x61a950b89185a1b481638063985360b2b051316053b961a996b7ba97b59781b5b985b18591856175b194a174816360b2b0513160712061a996b7b59781b5b9859185b194a174816370b2b0513160712075b921b950b8b59781b5b985918561b4b19481633160b12075b921b992b7b59781b5b9859185b9756475617561b4b194816354713160b120712075b954b921b992b7b59781b5b9859185647561b4b194816354713160b120712075b921b992b7b59781b5b985b9756475617561b4b194613254713160b120712075b954b921b992b7b597b985b975647561b4b1945471b120712075b921b992b7b597b197b9856475b19431907120b597b9857194215394a7b5975497b98597839853615253b8b597b985b97565b250b2)) = box30555_7_gram6_run0 := by decide +kernel

private def box30555_7_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30555_7_gram6_run0.bind (run row30555Orientation.signs 32 0x61a950b89185a1b481638063985360b2b051316053b961a996b7ba97b59781b5b985b18591856175b194a174816360b2b0513160712061a996b7b59781b5b9859185b194a174816370b2b0513160712075b921b950b8b59781b5b985918561b4b19481633160b12075b921b992b7b59781b5b9859185b9756475617561b4b194816354713160b120712075b954b921b992b7b59781b5b9859185647561b4b194816354713160b120712075b921b992b7b59781b5b985b9756475617561b4b194613254713160b120712075b954b921b992b7b597b985b9756475))).map Grid.toRows)
private def box30555_7_gram6_run32 : Option (Grid 12) := box30555_7_gram6_run32Rows.map Grid.ofRows
private theorem box30555_7_gram6_run32_eq : (box30555_7_gram6_run0.bind (run row30555Orientation.signs 32 0x61a950b89185a1b481638063985360b2b051316053b961a996b7ba97b59781b5b985b18591856175b194a174816360b2b0513160712061a996b7b59781b5b9859185b194a174816370b2b0513160712075b921b950b8b59781b5b985918561b4b19481633160b12075b921b992b7b59781b5b9859185b9756475617561b4b194816354713160b120712075b954b921b992b7b59781b5b9859185647561b4b194816354713160b120712075b921b992b7b59781b5b985b9756475617561b4b194613254713160b120712075b954b921b992b7b597b985b9756475)) = box30555_7_gram6_run32 := by decide +kernel

private def box30555_7_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30555_7_gram6_run32.bind (run row30555Orientation.signs 32 0x61a950b89185a1b481638063985360b2b051316053b961a996b7ba97b59781b5b985b18591856175b194a174816360b2b0513160712061a996b7b59781b5b9859185b194a174816370b2b0513160712075b921b950b8b59781b5b985918561b4b19481633160b12075b921b992b7b59781b5b9859185b9756475617561b4b194816354713160b120712075b954b921b992b7b59781b5b9859185))).map Grid.toRows)
private def box30555_7_gram6_run64 : Option (Grid 12) := box30555_7_gram6_run64Rows.map Grid.ofRows
private theorem box30555_7_gram6_run64_eq : (box30555_7_gram6_run32.bind (run row30555Orientation.signs 32 0x61a950b89185a1b481638063985360b2b051316053b961a996b7ba97b59781b5b985b18591856175b194a174816360b2b0513160712061a996b7b59781b5b9859185b194a174816370b2b0513160712075b921b950b8b59781b5b985918561b4b19481633160b12075b921b992b7b59781b5b9859185b9756475617561b4b194816354713160b120712075b954b921b992b7b59781b5b9859185)) = box30555_7_gram6_run64 := by decide +kernel

private def box30555_7_gram6_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30555_7_gram6_run64.bind (run row30555Orientation.signs 32 0x61a950b89185a1b481638063985360b2b051316053b961a996b7ba97b59781b5b985b18591856175b194a174816360b2b0513160712061a996b7b59781b5b9859185b194a174816370b2b0513160712075b921b950b8b59781b5))).map Grid.toRows)
private def box30555_7_gram6_run96 : Option (Grid 12) := box30555_7_gram6_run96Rows.map Grid.ofRows
private theorem box30555_7_gram6_run96_eq : (box30555_7_gram6_run64.bind (run row30555Orientation.signs 32 0x61a950b89185a1b481638063985360b2b051316053b961a996b7ba97b59781b5b985b18591856175b194a174816360b2b0513160712061a996b7b59781b5b9859185b194a174816370b2b0513160712075b921b950b8b59781b5)) = box30555_7_gram6_run96 := by decide +kernel

private def box30555_7_gram6_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30555_7_gram6_run96.bind (run row30555Orientation.signs 13 0x61a950b89185a1b481638063985360b2b051316053b961a996b7))).map Grid.toRows)
private def box30555_7_gram6_run128 : Option (Grid 12) := box30555_7_gram6_run128Rows.map Grid.ofRows
private theorem box30555_7_gram6_run128_eq : (box30555_7_gram6_run96.bind (run row30555Orientation.signs 13 0x61a950b89185a1b481638063985360b2b051316053b961a996b7)) = box30555_7_gram6_run128 := by decide +kernel

private theorem box30555_7_gram6_run : box30555_7_gram0_right.bind (run row30555Orientation.signs 141 0x61a950b89185a1b481638063985360b2b051316053b961a996b7ba97b59781b5b985b18591856175b194a174816360b2b0513160712061a996b7b59781b5b9859185b194a174816370b2b0513160712075b921b950b8b59781b5b985918561b4b19481633160b12075b921b992b7b59781b5b9859185b9756475617561b4b194816354713160b120712075b954b921b992b7b59781b5b9859185647561b4b194816354713160b120712075b921b992b7b59781b5b985b9756475617561b4b194613254713160b120712075b954b921b992b7b597b985b975647561b4b1945471b120712075b921b992b7b597b197b9856475b19431907120b597b9857194215394a7b5975497b98597839853615253b8b597b985b97565b250b2) = box30555_7_gram6_run128 :=
  run_from_eq row30555Orientation.signs 32 109 0x61a950b89185a1b481638063985360b2b051316053b961a996b7ba97b59781b5b985b18591856175b194a174816360b2b0513160712061a996b7b59781b5b9859185b194a174816370b2b0513160712075b921b950b8b59781b5b985918561b4b19481633160b12075b921b992b7b59781b5b9859185b9756475617561b4b194816354713160b120712075b954b921b992b7b59781b5b9859185647561b4b194816354713160b120712075b921b992b7b59781b5b985b9756475617561b4b194613254713160b120712075b954b921b992b7b597b985b975647561b4b1945471b120712075b921b992b7b597b197b9856475b19431907120b597b9857194215394a7b5975497b98597839853615253b8b597b985b97565b250b2 box30555_7_gram6_run0_eq (run_from_eq row30555Orientation.signs 32 77 0x61a950b89185a1b481638063985360b2b051316053b961a996b7ba97b59781b5b985b18591856175b194a174816360b2b0513160712061a996b7b59781b5b9859185b194a174816370b2b0513160712075b921b950b8b59781b5b985918561b4b19481633160b12075b921b992b7b59781b5b9859185b9756475617561b4b194816354713160b120712075b954b921b992b7b59781b5b9859185647561b4b194816354713160b120712075b921b992b7b59781b5b985b9756475617561b4b194613254713160b120712075b954b921b992b7b597b985b9756475 box30555_7_gram6_run32_eq (run_from_eq row30555Orientation.signs 32 45 0x61a950b89185a1b481638063985360b2b051316053b961a996b7ba97b59781b5b985b18591856175b194a174816360b2b0513160712061a996b7b59781b5b9859185b194a174816370b2b0513160712075b921b950b8b59781b5b985918561b4b19481633160b12075b921b992b7b59781b5b9859185b9756475617561b4b194816354713160b120712075b954b921b992b7b59781b5b9859185 box30555_7_gram6_run64_eq (run_from_eq row30555Orientation.signs 32 13 0x61a950b89185a1b481638063985360b2b051316053b961a996b7ba97b59781b5b985b18591856175b194a174816360b2b0513160712061a996b7b59781b5b9859185b194a174816370b2b0513160712075b921b950b8b59781b5 box30555_7_gram6_run96_eq (box30555_7_gram6_run128_eq))))

private def box30555_7_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30555Orientation.signs box30555_7_gram6_run128 0 0 5 11 (115133138168644) false).map Grid.toRows)
private def box30555_7_gram6_left : Option (Grid 12) := box30555_7_gram6_leftRows.map Grid.ofRows
private theorem box30555_7_gram6_left_eq : splitChild? row30555Orientation.signs box30555_7_gram6_run128 0 0 5 11 (115133138168644) false = box30555_7_gram6_left := by decide +kernel

private def box30555_7_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30555Orientation.signs box30555_7_gram6_run128 0 0 5 11 (115133138168644) true).map Grid.toRows)
private def box30555_7_gram6_right : Option (Grid 12) := box30555_7_gram6_rightRows.map Grid.ofRows
private theorem box30555_7_gram6_right_eq : splitChild? row30555Orientation.signs box30555_7_gram6_run128 0 0 5 11 (115133138168644) true = box30555_7_gram6_right := by decide +kernel

private def box30555_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30555_7_gram6_left.bind (run row30555Orientation.signs 1 0x6510))).map Grid.toRows)
private def box30555_7_gram7_run0 : Option (Grid 12) := box30555_7_gram7_run0Rows.map Grid.ofRows
private theorem box30555_7_gram7_run0_eq : (box30555_7_gram6_left.bind (run row30555Orientation.signs 1 0x6510)) = box30555_7_gram7_run0 := by decide +kernel

private theorem box30555_7_gram7_run : box30555_7_gram6_left.bind (run row30555Orientation.signs 1 0x6510) = box30555_7_gram7_run0 :=
  box30555_7_gram7_run0_eq

def box30555_7_gram7 : Tree 12 := .close 1 0x6510
private theorem box30555_7_gram7_checked : box30555_7_gram7.checkToFrom row30555Orientation.signs (fun _ => false) box30555_7_gram6_left = true :=
  Tree.checkToFrom_close_eq box30555_7_gram7_run (by decide +kernel)

private def box30555_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30555_7_gram6_right.bind (run row30555Orientation.signs 1 0x6510))).map Grid.toRows)
private def box30555_7_gram8_run0 : Option (Grid 12) := box30555_7_gram8_run0Rows.map Grid.ofRows
private theorem box30555_7_gram8_run0_eq : (box30555_7_gram6_right.bind (run row30555Orientation.signs 1 0x6510)) = box30555_7_gram8_run0 := by decide +kernel

private theorem box30555_7_gram8_run : box30555_7_gram6_right.bind (run row30555Orientation.signs 1 0x6510) = box30555_7_gram8_run0 :=
  box30555_7_gram8_run0_eq

def box30555_7_gram8 : Tree 12 := .close 1 0x6510
private theorem box30555_7_gram8_checked : box30555_7_gram8.checkToFrom row30555Orientation.signs (fun _ => false) box30555_7_gram6_right = true :=
  Tree.checkToFrom_close_eq box30555_7_gram8_run (by decide +kernel)

def box30555_7_gram6 : Tree 12 := .split 141 0x61a950b89185a1b481638063985360b2b051316053b961a996b7ba97b59781b5b985b18591856175b194a174816360b2b0513160712061a996b7b59781b5b9859185b194a174816370b2b0513160712075b921b950b8b59781b5b985918561b4b19481633160b12075b921b992b7b59781b5b9859185b9756475617561b4b194816354713160b120712075b954b921b992b7b59781b5b9859185647561b4b194816354713160b120712075b921b992b7b59781b5b985b9756475617561b4b194613254713160b120712075b954b921b992b7b597b985b975647561b4b1945471b120712075b921b992b7b597b197b9856475b19431907120b597b9857194215394a7b5975497b98597839853615253b8b597b985b97565b250b2 5 11 (115133138168644) box30555_7_gram7 box30555_7_gram8
private theorem box30555_7_gram6_checked : box30555_7_gram6.checkToFrom row30555Orientation.signs (fun _ => false) box30555_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box30555_7_gram6_run box30555_7_gram6_left_eq box30555_7_gram6_right_eq box30555_7_gram7_checked box30555_7_gram8_checked

def box30555_7_gram0 : Tree 12 := .split 34 0xb983978387b286b2712063b7b382b082b372607282b03260b52050b832b79875a194807387b270b260b2b382b082b072706282b03260706360b2b082b5728762b0623280 5 11 (93907589250346) box30555_7_gram1 box30555_7_gram6
private theorem box30555_7_gram0_checked : box30555_7_gram0.checkToFrom row30555Orientation.signs (fun _ => false) box30555_7_start = true :=
  Tree.checkToFrom_split_eq box30555_7_gram0_run box30555_7_gram0_left_eq box30555_7_gram0_right_eq box30555_7_gram1_checked box30555_7_gram6_checked

def box30555_7 : CoherenceTree 12 := .box box30555_7_gram0

theorem box30555_7_checked : box30555_7.withAngles row30555Pattern row30555Orientation.signs row30555Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30555Pattern) (s := row30555Orientation.signs) (cuts := row30555Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box30555_7_gram0)
    box30555_7_start_eq box30555_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
