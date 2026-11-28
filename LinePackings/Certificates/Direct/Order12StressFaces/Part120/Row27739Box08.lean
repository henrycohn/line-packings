module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27739Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27739Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27739 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27739_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27739Pattern row27739Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box27739_8_start : Option (Grid 12) := box27739_8_startRows.map Grid.ofRows
private theorem box27739_8_start_eq : (some (angleStart row27739Pattern row27739Cuts (206743370393976, 207112806300908))) = box27739_8_start := by decide +kernel

private def box27739_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_8_start.bind (run row27739Orientation.signs 11 0x32107054502121507395a8b46152a052857184718541))).map Grid.toRows)
private def box27739_8_gram0_run0 : Option (Grid 12) := box27739_8_gram0_run0Rows.map Grid.ofRows
private theorem box27739_8_gram0_run0_eq : (box27739_8_start.bind (run row27739Orientation.signs 11 0x32107054502121507395a8b46152a052857184718541)) = box27739_8_gram0_run0 := by decide +kernel

private theorem box27739_8_gram0_run : box27739_8_start.bind (run row27739Orientation.signs 11 0x32107054502121507395a8b46152a052857184718541) = box27739_8_gram0_run0 :=
  box27739_8_gram0_run0_eq

private def box27739_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27739Orientation.signs box27739_8_gram0_run0 0 0 0 7 (98061061993570) false).map Grid.toRows)
private def box27739_8_gram0_left : Option (Grid 12) := box27739_8_gram0_leftRows.map Grid.ofRows
private theorem box27739_8_gram0_left_eq : splitChild? row27739Orientation.signs box27739_8_gram0_run0 0 0 0 7 (98061061993570) false = box27739_8_gram0_left := by decide +kernel

private def box27739_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27739Orientation.signs box27739_8_gram0_run0 0 0 0 7 (98061061993570) true).map Grid.toRows)
private def box27739_8_gram0_right : Option (Grid 12) := box27739_8_gram0_rightRows.map Grid.ofRows
private theorem box27739_8_gram0_right_eq : splitChild? row27739Orientation.signs box27739_8_gram0_run0 0 0 0 7 (98061061993570) true = box27739_8_gram0_right := by decide +kernel

private def box27739_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_8_gram0_left.bind (run row27739Orientation.signs 32 0x108381b2b182b28182718071b17021303210b2a6a26580b465a38193b683a2538652b78185718471827186213270b170a3509840b740b340213073105310321086ba80b4a384b18465a36593819361934371705140515021b6904390327091702170a350a8409840a340b1408620a31073105310b0a480a4b084a08460524371827180717051405150219740213052103210b0838073507143903270731050747054407170515021213080a4a08450744071327097307310))).map Grid.toRows)
private def box27739_8_gram1_run0 : Option (Grid 12) := box27739_8_gram1_run0Rows.map Grid.ofRows
private theorem box27739_8_gram1_run0_eq : (box27739_8_gram0_left.bind (run row27739Orientation.signs 32 0x108381b2b182b28182718071b17021303210b2a6a26580b465a38193b683a2538652b78185718471827186213270b170a3509840b740b340213073105310321086ba80b4a384b18465a36593819361934371705140515021b6904390327091702170a350a8409840a340b1408620a31073105310b0a480a4b084a08460524371827180717051405150219740213052103210b0838073507143903270731050747054407170515021213080a4a08450744071327097307310)) = box27739_8_gram1_run0 := by decide +kernel

private def box27739_8_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_8_gram1_run0.bind (run row27739Orientation.signs 32 0x108381b2b182b28182718071b17021303210b2a6a26580b465a38193b683a2538652b78185718471827186213270b170a3509840b740b340213073105310321086ba80b4a384b18465a36593819361934371705140515021b6904390327091702170a350a8409840a340b1408620a31073105310b0a480a4))).map Grid.toRows)
private def box27739_8_gram1_run32 : Option (Grid 12) := box27739_8_gram1_run32Rows.map Grid.ofRows
private theorem box27739_8_gram1_run32_eq : (box27739_8_gram1_run0.bind (run row27739Orientation.signs 32 0x108381b2b182b28182718071b17021303210b2a6a26580b465a38193b683a2538652b78185718471827186213270b170a3509840b740b340213073105310321086ba80b4a384b18465a36593819361934371705140515021b6904390327091702170a350a8409840a340b1408620a31073105310b0a480a4)) = box27739_8_gram1_run32 := by decide +kernel

private def box27739_8_gram1_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_8_gram1_run32.bind (run row27739Orientation.signs 28 0x108381b2b182b28182718071b17021303210b2a6a26580b465a38193b683a2538652b78185718471827186213270b170a3509840b740b340))).map Grid.toRows)
private def box27739_8_gram1_run64 : Option (Grid 12) := box27739_8_gram1_run64Rows.map Grid.ofRows
private theorem box27739_8_gram1_run64_eq : (box27739_8_gram1_run32.bind (run row27739Orientation.signs 28 0x108381b2b182b28182718071b17021303210b2a6a26580b465a38193b683a2538652b78185718471827186213270b170a3509840b740b340)) = box27739_8_gram1_run64 := by decide +kernel

private theorem box27739_8_gram1_run : box27739_8_gram0_left.bind (run row27739Orientation.signs 92 0x108381b2b182b28182718071b17021303210b2a6a26580b465a38193b683a2538652b78185718471827186213270b170a3509840b740b340213073105310321086ba80b4a384b18465a36593819361934371705140515021b6904390327091702170a350a8409840a340b1408620a31073105310b0a480a4b084a08460524371827180717051405150219740213052103210b0838073507143903270731050747054407170515021213080a4a08450744071327097307310) = box27739_8_gram1_run64 :=
  run_from_eq row27739Orientation.signs 32 60 0x108381b2b182b28182718071b17021303210b2a6a26580b465a38193b683a2538652b78185718471827186213270b170a3509840b740b340213073105310321086ba80b4a384b18465a36593819361934371705140515021b6904390327091702170a350a8409840a340b1408620a31073105310b0a480a4b084a08460524371827180717051405150219740213052103210b0838073507143903270731050747054407170515021213080a4a08450744071327097307310 box27739_8_gram1_run0_eq (run_from_eq row27739Orientation.signs 32 28 0x108381b2b182b28182718071b17021303210b2a6a26580b465a38193b683a2538652b78185718471827186213270b170a3509840b740b340213073105310321086ba80b4a384b18465a36593819361934371705140515021b6904390327091702170a350a8409840a340b1408620a31073105310b0a480a4 box27739_8_gram1_run32_eq (box27739_8_gram1_run64_eq))

def box27739_8_gram1 : Tree 12 := .close 92 0x108381b2b182b28182718071b17021303210b2a6a26580b465a38193b683a2538652b78185718471827186213270b170a3509840b740b340213073105310321086ba80b4a384b18465a36593819361934371705140515021b6904390327091702170a350a8409840a340b1408620a31073105310b0a480a4b084a08460524371827180717051405150219740213052103210b0838073507143903270731050747054407170515021213080a4a08450744071327097307310
private theorem box27739_8_gram1_checked : box27739_8_gram1.checkToFrom row27739Orientation.signs (fun _ => false) box27739_8_gram0_left = true :=
  Tree.checkToFrom_close_eq box27739_8_gram1_run (by decide +kernel)

private def box27739_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_8_gram0_right.bind (run row27739Orientation.signs 3 0xb38443505071))).map Grid.toRows)
private def box27739_8_gram2_run0 : Option (Grid 12) := box27739_8_gram2_run0Rows.map Grid.ofRows
private theorem box27739_8_gram2_run0_eq : (box27739_8_gram0_right.bind (run row27739Orientation.signs 3 0xb38443505071)) = box27739_8_gram2_run0 := by decide +kernel

private theorem box27739_8_gram2_run : box27739_8_gram0_right.bind (run row27739Orientation.signs 3 0xb38443505071) = box27739_8_gram2_run0 :=
  box27739_8_gram2_run0_eq

private def box27739_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27739Orientation.signs box27739_8_gram2_run0 0 0 0 7 (132808757355360) false).map Grid.toRows)
private def box27739_8_gram2_left : Option (Grid 12) := box27739_8_gram2_leftRows.map Grid.ofRows
private theorem box27739_8_gram2_left_eq : splitChild? row27739Orientation.signs box27739_8_gram2_run0 0 0 0 7 (132808757355360) false = box27739_8_gram2_left := by decide +kernel

private def box27739_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27739Orientation.signs box27739_8_gram2_run0 0 0 0 7 (132808757355360) true).map Grid.toRows)
private def box27739_8_gram2_right : Option (Grid 12) := box27739_8_gram2_rightRows.map Grid.ofRows
private theorem box27739_8_gram2_right_eq : splitChild? row27739Orientation.signs box27739_8_gram2_run0 0 0 0 7 (132808757355360) true = box27739_8_gram2_right := by decide +kernel

private theorem box27739_8_gram3_run : box27739_8_gram2_left.bind (run row27739Orientation.signs 0 0x0) = box27739_8_gram2_left :=
  run_from_zero row27739Orientation.signs 0 box27739_8_gram2_left

private def box27739_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27739Orientation.signs box27739_8_gram2_left 0 0 0 7 (115434909674465) false).map Grid.toRows)
private def box27739_8_gram3_left : Option (Grid 12) := box27739_8_gram3_leftRows.map Grid.ofRows
private theorem box27739_8_gram3_left_eq : splitChild? row27739Orientation.signs box27739_8_gram2_left 0 0 0 7 (115434909674465) false = box27739_8_gram3_left := by decide +kernel

private def box27739_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27739Orientation.signs box27739_8_gram2_left 0 0 0 7 (115434909674465) true).map Grid.toRows)
private def box27739_8_gram3_right : Option (Grid 12) := box27739_8_gram3_rightRows.map Grid.ofRows
private theorem box27739_8_gram3_right_eq : splitChild? row27739Orientation.signs box27739_8_gram2_left 0 0 0 7 (115434909674465) true = box27739_8_gram3_right := by decide +kernel

private def box27739_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_8_gram3_left.bind (run row27739Orientation.signs 32 0x21b8b296b1a59265a165b5939253615265bab621531032106197b296b695b284b184a1849174827152714271507192317621b29092702170b150a8409740b5409540b3402130b0a4b084a0845074b0836173807397537653425391434371407132707310))).map Grid.toRows)
private def box27739_8_gram4_run0 : Option (Grid 12) := box27739_8_gram4_run0Rows.map Grid.ofRows
private theorem box27739_8_gram4_run0_eq : (box27739_8_gram3_left.bind (run row27739Orientation.signs 32 0x21b8b296b1a59265a165b5939253615265bab621531032106197b296b695b284b184a1849174827152714271507192317621b29092702170b150a8409740b5409540b3402130b0a4b084a0845074b0836173807397537653425391434371407132707310)) = box27739_8_gram4_run0 := by decide +kernel

private def box27739_8_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_8_gram4_run0.bind (run row27739Orientation.signs 18 0x21b8b296b1a59265a165b5939253615265bab621531032106197b296b695b284b184a184))).map Grid.toRows)
private def box27739_8_gram4_run32 : Option (Grid 12) := box27739_8_gram4_run32Rows.map Grid.ofRows
private theorem box27739_8_gram4_run32_eq : (box27739_8_gram4_run0.bind (run row27739Orientation.signs 18 0x21b8b296b1a59265a165b5939253615265bab621531032106197b296b695b284b184a184)) = box27739_8_gram4_run32 := by decide +kernel

private theorem box27739_8_gram4_run : box27739_8_gram3_left.bind (run row27739Orientation.signs 50 0x21b8b296b1a59265a165b5939253615265bab621531032106197b296b695b284b184a1849174827152714271507192317621b29092702170b150a8409740b5409540b3402130b0a4b084a0845074b0836173807397537653425391434371407132707310) = box27739_8_gram4_run32 :=
  run_from_eq row27739Orientation.signs 32 18 0x21b8b296b1a59265a165b5939253615265bab621531032106197b296b695b284b184a1849174827152714271507192317621b29092702170b150a8409740b5409540b3402130b0a4b084a0845074b0836173807397537653425391434371407132707310 box27739_8_gram4_run0_eq (box27739_8_gram4_run32_eq)

def box27739_8_gram4 : Tree 12 := .close 50 0x21b8b296b1a59265a165b5939253615265bab621531032106197b296b695b284b184a1849174827152714271507192317621b29092702170b150a8409740b5409540b3402130b0a4b084a0845074b0836173807397537653425391434371407132707310
private theorem box27739_8_gram4_checked : box27739_8_gram4.checkToFrom row27739Orientation.signs (fun _ => false) box27739_8_gram3_left = true :=
  Tree.checkToFrom_close_eq box27739_8_gram4_run (by decide +kernel)

private def box27739_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_8_gram3_right.bind (run row27739Orientation.signs 12 0x954090535341403143509540b08390534371807150717310))).map Grid.toRows)
private def box27739_8_gram5_run0 : Option (Grid 12) := box27739_8_gram5_run0Rows.map Grid.ofRows
private theorem box27739_8_gram5_run0_eq : (box27739_8_gram3_right.bind (run row27739Orientation.signs 12 0x954090535341403143509540b08390534371807150717310)) = box27739_8_gram5_run0 := by decide +kernel

private theorem box27739_8_gram5_run : box27739_8_gram3_right.bind (run row27739Orientation.signs 12 0x954090535341403143509540b08390534371807150717310) = box27739_8_gram5_run0 :=
  box27739_8_gram5_run0_eq

private def box27739_8_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27739Orientation.signs box27739_8_gram5_run0 0 0 0 7 (124121833514912) false).map Grid.toRows)
private def box27739_8_gram5_left : Option (Grid 12) := box27739_8_gram5_leftRows.map Grid.ofRows
private theorem box27739_8_gram5_left_eq : splitChild? row27739Orientation.signs box27739_8_gram5_run0 0 0 0 7 (124121833514912) false = box27739_8_gram5_left := by decide +kernel

private def box27739_8_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27739Orientation.signs box27739_8_gram5_run0 0 0 0 7 (124121833514912) true).map Grid.toRows)
private def box27739_8_gram5_right : Option (Grid 12) := box27739_8_gram5_rightRows.map Grid.ofRows
private theorem box27739_8_gram5_right_eq : splitChild? row27739Orientation.signs box27739_8_gram5_run0 0 0 0 7 (124121833514912) true = box27739_8_gram5_right := by decide +kernel

private def box27739_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_8_gram5_left.bind (run row27739Orientation.signs 27 0x86a5a8b465a3863265328571847182715271534186212170a3408620a395a08482738173617321738073605353714371407132707310))).map Grid.toRows)
private def box27739_8_gram6_run0 : Option (Grid 12) := box27739_8_gram6_run0Rows.map Grid.ofRows
private theorem box27739_8_gram6_run0_eq : (box27739_8_gram5_left.bind (run row27739Orientation.signs 27 0x86a5a8b465a3863265328571847182715271534186212170a3408620a395a08482738173617321738073605353714371407132707310)) = box27739_8_gram6_run0 := by decide +kernel

private theorem box27739_8_gram6_run : box27739_8_gram5_left.bind (run row27739Orientation.signs 27 0x86a5a8b465a3863265328571847182715271534186212170a3408620a395a08482738173617321738073605353714371407132707310) = box27739_8_gram6_run0 :=
  box27739_8_gram6_run0_eq

def box27739_8_gram6 : Tree 12 := .close 27 0x86a5a8b465a3863265328571847182715271534186212170a3408620a395a08482738173617321738073605353714371407132707310
private theorem box27739_8_gram6_checked : box27739_8_gram6.checkToFrom row27739Orientation.signs (fun _ => false) box27739_8_gram5_left = true :=
  Tree.checkToFrom_close_eq box27739_8_gram6_run (by decide +kernel)

private def box27739_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_8_gram5_right.bind (run row27739Orientation.signs 32 0x817686a561757632327065ba65877386857686a5b695b590954065bab695b0a4b084a084b5939053653286714071534140319540b384617390538672763243718071507132707310))).map Grid.toRows)
private def box27739_8_gram7_run0 : Option (Grid 12) := box27739_8_gram7_run0Rows.map Grid.ofRows
private theorem box27739_8_gram7_run0_eq : (box27739_8_gram5_right.bind (run row27739Orientation.signs 32 0x817686a561757632327065ba65877386857686a5b695b590954065bab695b0a4b084a084b5939053653286714071534140319540b384617390538672763243718071507132707310)) = box27739_8_gram7_run0 := by decide +kernel

private def box27739_8_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_8_gram7_run0.bind (run row27739Orientation.signs 4 0x817686a561757632))).map Grid.toRows)
private def box27739_8_gram7_run32 : Option (Grid 12) := box27739_8_gram7_run32Rows.map Grid.ofRows
private theorem box27739_8_gram7_run32_eq : (box27739_8_gram7_run0.bind (run row27739Orientation.signs 4 0x817686a561757632)) = box27739_8_gram7_run32 := by decide +kernel

private theorem box27739_8_gram7_run : box27739_8_gram5_right.bind (run row27739Orientation.signs 36 0x817686a561757632327065ba65877386857686a5b695b590954065bab695b0a4b084a084b5939053653286714071534140319540b384617390538672763243718071507132707310) = box27739_8_gram7_run32 :=
  run_from_eq row27739Orientation.signs 32 4 0x817686a561757632327065ba65877386857686a5b695b590954065bab695b0a4b084a084b5939053653286714071534140319540b384617390538672763243718071507132707310 box27739_8_gram7_run0_eq (box27739_8_gram7_run32_eq)

def box27739_8_gram7 : Tree 12 := .close 36 0x817686a561757632327065ba65877386857686a5b695b590954065bab695b0a4b084a084b5939053653286714071534140319540b384617390538672763243718071507132707310
private theorem box27739_8_gram7_checked : box27739_8_gram7.checkToFrom row27739Orientation.signs (fun _ => false) box27739_8_gram5_right = true :=
  Tree.checkToFrom_close_eq box27739_8_gram7_run (by decide +kernel)

def box27739_8_gram5 : Tree 12 := .split 12 0x954090535341403143509540b08390534371807150717310 0 7 (124121833514912) box27739_8_gram6 box27739_8_gram7
private theorem box27739_8_gram5_checked : box27739_8_gram5.checkToFrom row27739Orientation.signs (fun _ => false) box27739_8_gram3_right = true :=
  Tree.checkToFrom_split_eq box27739_8_gram5_run box27739_8_gram5_left_eq box27739_8_gram5_right_eq box27739_8_gram6_checked box27739_8_gram7_checked

def box27739_8_gram3 : Tree 12 := .split 0 0x0 0 7 (115434909674465) box27739_8_gram4 box27739_8_gram5
private theorem box27739_8_gram3_checked : box27739_8_gram3.checkToFrom row27739Orientation.signs (fun _ => false) box27739_8_gram2_left = true :=
  Tree.checkToFrom_split_eq box27739_8_gram3_run box27739_8_gram3_left_eq box27739_8_gram3_right_eq box27739_8_gram4_checked box27739_8_gram5_checked

private def box27739_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_8_gram2_right.bind (run row27739Orientation.signs 21 0x5362325065bab695527365325341b590325095407310b084b08390535371437180715071407170317310))).map Grid.toRows)
private def box27739_8_gram8_run0 : Option (Grid 12) := box27739_8_gram8_run0Rows.map Grid.ofRows
private theorem box27739_8_gram8_run0_eq : (box27739_8_gram2_right.bind (run row27739Orientation.signs 21 0x5362325065bab695527365325341b590325095407310b084b08390535371437180715071407170317310)) = box27739_8_gram8_run0 := by decide +kernel

private theorem box27739_8_gram8_run : box27739_8_gram2_right.bind (run row27739Orientation.signs 21 0x5362325065bab695527365325341b590325095407310b084b08390535371437180715071407170317310) = box27739_8_gram8_run0 :=
  box27739_8_gram8_run0_eq

def box27739_8_gram8 : Tree 12 := .close 21 0x5362325065bab695527365325341b590325095407310b084b08390535371437180715071407170317310
private theorem box27739_8_gram8_checked : box27739_8_gram8.checkToFrom row27739Orientation.signs (fun _ => false) box27739_8_gram2_right = true :=
  Tree.checkToFrom_close_eq box27739_8_gram8_run (by decide +kernel)

def box27739_8_gram2 : Tree 12 := .split 3 0xb38443505071 0 7 (132808757355360) box27739_8_gram3 box27739_8_gram8
private theorem box27739_8_gram2_checked : box27739_8_gram2.checkToFrom row27739Orientation.signs (fun _ => false) box27739_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box27739_8_gram2_run box27739_8_gram2_left_eq box27739_8_gram2_right_eq box27739_8_gram3_checked box27739_8_gram8_checked

def box27739_8_gram0 : Tree 12 := .split 11 0x32107054502121507395a8b46152a052857184718541 0 7 (98061061993570) box27739_8_gram1 box27739_8_gram2
private theorem box27739_8_gram0_checked : box27739_8_gram0.checkToFrom row27739Orientation.signs (fun _ => false) box27739_8_start = true :=
  Tree.checkToFrom_split_eq box27739_8_gram0_run box27739_8_gram0_left_eq box27739_8_gram0_right_eq box27739_8_gram1_checked box27739_8_gram2_checked

def box27739_8 : CoherenceTree 12 := .box box27739_8_gram0

theorem box27739_8_checked : box27739_8.withAngles row27739Pattern row27739Orientation.signs row27739Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27739Pattern) (s := row27739Orientation.signs) (cuts := row27739Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box27739_8_gram0)
    box27739_8_start_eq box27739_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
