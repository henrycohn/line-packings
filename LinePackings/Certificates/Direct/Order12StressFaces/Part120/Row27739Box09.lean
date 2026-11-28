module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27739Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27739Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27739 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27739_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27739Pattern row27739Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box27739_9_start : Option (Grid 12) := box27739_9_startRows.map Grid.ofRows
private theorem box27739_9_start_eq : (some (angleStart row27739Pattern row27739Cuts (207112806300908, 207482242207841))) = box27739_9_start := by decide +kernel

private def box27739_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_9_start.bind (run row27739Orientation.signs 12 0x32107395a8b4b18470546152a05285718471854150212150))).map Grid.toRows)
private def box27739_9_gram0_run0 : Option (Grid 12) := box27739_9_gram0_run0Rows.map Grid.ofRows
private theorem box27739_9_gram0_run0_eq : (box27739_9_start.bind (run row27739Orientation.signs 12 0x32107395a8b4b18470546152a05285718471854150212150)) = box27739_9_gram0_run0 := by decide +kernel

private theorem box27739_9_gram0_run : box27739_9_start.bind (run row27739Orientation.signs 12 0x32107395a8b4b18470546152a05285718471854150212150) = box27739_9_gram0_run0 :=
  box27739_9_gram0_run0_eq

private def box27739_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27739Orientation.signs box27739_9_gram0_run0 0 0 0 7 (97286477194545) false).map Grid.toRows)
private def box27739_9_gram0_left : Option (Grid 12) := box27739_9_gram0_leftRows.map Grid.ofRows
private theorem box27739_9_gram0_left_eq : splitChild? row27739Orientation.signs box27739_9_gram0_run0 0 0 0 7 (97286477194545) false = box27739_9_gram0_left := by decide +kernel

private def box27739_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27739Orientation.signs box27739_9_gram0_run0 0 0 0 7 (97286477194545) true).map Grid.toRows)
private def box27739_9_gram0_right : Option (Grid 12) := box27739_9_gram0_rightRows.map Grid.ofRows
private theorem box27739_9_gram0_right_eq : splitChild? row27739Orientation.signs box27739_9_gram0_run0 0 0 0 7 (97286477194545) true = box27739_9_gram0_right := by decide +kernel

private def box27739_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_9_gram0_left.bind (run row27739Orientation.signs 32 0x21b8b2969265b1748193925391b2b1828271b7212130321065bab187b29681939253b721b62132709840b540954021307310531032106197b29680b4b284b184925390537632847182714271807170514051b62176215021327021307310531032106197b296b695b284b184917481939253b2818271427170515021b2903270917021709840b7409740b5409540b14073105310b0a480a4b084a08480714251705140515021213052103210b0838073765350713270213073103210b3975074705440717051502132702130731080a4a08450747054407132707310))).map Grid.toRows)
private def box27739_9_gram1_run0 : Option (Grid 12) := box27739_9_gram1_run0Rows.map Grid.ofRows
private theorem box27739_9_gram1_run0_eq : (box27739_9_gram0_left.bind (run row27739Orientation.signs 32 0x21b8b2969265b1748193925391b2b1828271b7212130321065bab187b29681939253b721b62132709840b540954021307310531032106197b29680b4b284b184925390537632847182714271807170514051b62176215021327021307310531032106197b296b695b284b184917481939253b2818271427170515021b2903270917021709840b7409740b5409540b14073105310b0a480a4b084a08480714251705140515021213052103210b0838073765350713270213073103210b3975074705440717051502132702130731080a4a08450747054407132707310)) = box27739_9_gram1_run0 := by decide +kernel

private def box27739_9_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_9_gram1_run0.bind (run row27739Orientation.signs 32 0x21b8b2969265b1748193925391b2b1828271b7212130321065bab187b29681939253b721b62132709840b540954021307310531032106197b29680b4b284b184925390537632847182714271807170514051b62176215021327021307310531032106197b296b695b284b184917481939253b2818271427170515021b2903270917021709840b7409740b5409540b14073105310b0a480a4b084a084))).map Grid.toRows)
private def box27739_9_gram1_run32 : Option (Grid 12) := box27739_9_gram1_run32Rows.map Grid.ofRows
private theorem box27739_9_gram1_run32_eq : (box27739_9_gram1_run0.bind (run row27739Orientation.signs 32 0x21b8b2969265b1748193925391b2b1828271b7212130321065bab187b29681939253b721b62132709840b540954021307310531032106197b29680b4b284b184925390537632847182714271807170514051b62176215021327021307310531032106197b296b695b284b184917481939253b2818271427170515021b2903270917021709840b7409740b5409540b14073105310b0a480a4b084a084)) = box27739_9_gram1_run32 := by decide +kernel

private def box27739_9_gram1_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_9_gram1_run32.bind (run row27739Orientation.signs 32 0x21b8b2969265b1748193925391b2b1828271b7212130321065bab187b29681939253b721b62132709840b540954021307310531032106197b29680b4b284b184925390537632847182714271807170514051b6217621502132702130))).map Grid.toRows)
private def box27739_9_gram1_run64 : Option (Grid 12) := box27739_9_gram1_run64Rows.map Grid.ofRows
private theorem box27739_9_gram1_run64_eq : (box27739_9_gram1_run32.bind (run row27739Orientation.signs 32 0x21b8b2969265b1748193925391b2b1828271b7212130321065bab187b29681939253b721b62132709840b540954021307310531032106197b29680b4b284b184925390537632847182714271807170514051b6217621502132702130)) = box27739_9_gram1_run64 := by decide +kernel

private def box27739_9_gram1_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_9_gram1_run64.bind (run row27739Orientation.signs 14 0x21b8b2969265b1748193925391b2b1828271b7212130321065bab187))).map Grid.toRows)
private def box27739_9_gram1_run96 : Option (Grid 12) := box27739_9_gram1_run96Rows.map Grid.ofRows
private theorem box27739_9_gram1_run96_eq : (box27739_9_gram1_run64.bind (run row27739Orientation.signs 14 0x21b8b2969265b1748193925391b2b1828271b7212130321065bab187)) = box27739_9_gram1_run96 := by decide +kernel

private theorem box27739_9_gram1_run : box27739_9_gram0_left.bind (run row27739Orientation.signs 110 0x21b8b2969265b1748193925391b2b1828271b7212130321065bab187b29681939253b721b62132709840b540954021307310531032106197b29680b4b284b184925390537632847182714271807170514051b62176215021327021307310531032106197b296b695b284b184917481939253b2818271427170515021b2903270917021709840b7409740b5409540b14073105310b0a480a4b084a08480714251705140515021213052103210b0838073765350713270213073103210b3975074705440717051502132702130731080a4a08450747054407132707310) = box27739_9_gram1_run96 :=
  run_from_eq row27739Orientation.signs 32 78 0x21b8b2969265b1748193925391b2b1828271b7212130321065bab187b29681939253b721b62132709840b540954021307310531032106197b29680b4b284b184925390537632847182714271807170514051b62176215021327021307310531032106197b296b695b284b184917481939253b2818271427170515021b2903270917021709840b7409740b5409540b14073105310b0a480a4b084a08480714251705140515021213052103210b0838073765350713270213073103210b3975074705440717051502132702130731080a4a08450747054407132707310 box27739_9_gram1_run0_eq (run_from_eq row27739Orientation.signs 32 46 0x21b8b2969265b1748193925391b2b1828271b7212130321065bab187b29681939253b721b62132709840b540954021307310531032106197b29680b4b284b184925390537632847182714271807170514051b62176215021327021307310531032106197b296b695b284b184917481939253b2818271427170515021b2903270917021709840b7409740b5409540b14073105310b0a480a4b084a084 box27739_9_gram1_run32_eq (run_from_eq row27739Orientation.signs 32 14 0x21b8b2969265b1748193925391b2b1828271b7212130321065bab187b29681939253b721b62132709840b540954021307310531032106197b29680b4b284b184925390537632847182714271807170514051b6217621502132702130 box27739_9_gram1_run64_eq (box27739_9_gram1_run96_eq)))

def box27739_9_gram1 : Tree 12 := .close 110 0x21b8b2969265b1748193925391b2b1828271b7212130321065bab187b29681939253b721b62132709840b540954021307310531032106197b29680b4b284b184925390537632847182714271807170514051b62176215021327021307310531032106197b296b695b284b184917481939253b2818271427170515021b2903270917021709840b7409740b5409540b14073105310b0a480a4b084a08480714251705140515021213052103210b0838073765350713270213073103210b3975074705440717051502132702130731080a4a08450747054407132707310
private theorem box27739_9_gram1_checked : box27739_9_gram1.checkToFrom row27739Orientation.signs (fun _ => false) box27739_9_gram0_left = true :=
  Tree.checkToFrom_close_eq box27739_9_gram1_run (by decide +kernel)

private def box27739_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_9_gram0_right.bind (run row27739Orientation.signs 5 0xb3844350905380715071))).map Grid.toRows)
private def box27739_9_gram2_run0 : Option (Grid 12) := box27739_9_gram2_run0Rows.map Grid.ofRows
private theorem box27739_9_gram2_run0_eq : (box27739_9_gram0_right.bind (run row27739Orientation.signs 5 0xb3844350905380715071)) = box27739_9_gram2_run0 := by decide +kernel

private theorem box27739_9_gram2_run : box27739_9_gram0_right.bind (run row27739Orientation.signs 5 0xb3844350905380715071) = box27739_9_gram2_run0 :=
  box27739_9_gram2_run0_eq

private def box27739_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27739Orientation.signs box27739_9_gram2_run0 0 0 0 7 (131584486689125) false).map Grid.toRows)
private def box27739_9_gram2_left : Option (Grid 12) := box27739_9_gram2_leftRows.map Grid.ofRows
private theorem box27739_9_gram2_left_eq : splitChild? row27739Orientation.signs box27739_9_gram2_run0 0 0 0 7 (131584486689125) false = box27739_9_gram2_left := by decide +kernel

private def box27739_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27739Orientation.signs box27739_9_gram2_run0 0 0 0 7 (131584486689125) true).map Grid.toRows)
private def box27739_9_gram2_right : Option (Grid 12) := box27739_9_gram2_rightRows.map Grid.ofRows
private theorem box27739_9_gram2_right_eq : splitChild? row27739Orientation.signs box27739_9_gram2_run0 0 0 0 7 (131584486689125) true = box27739_9_gram2_right := by decide +kernel

private theorem box27739_9_gram3_run : box27739_9_gram2_left.bind (run row27739Orientation.signs 0 0x0) = box27739_9_gram2_left :=
  run_from_zero row27739Orientation.signs 0 box27739_9_gram2_left

private def box27739_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27739Orientation.signs box27739_9_gram2_left 0 0 0 7 (114435481941835) false).map Grid.toRows)
private def box27739_9_gram3_left : Option (Grid 12) := box27739_9_gram3_leftRows.map Grid.ofRows
private theorem box27739_9_gram3_left_eq : splitChild? row27739Orientation.signs box27739_9_gram2_left 0 0 0 7 (114435481941835) false = box27739_9_gram3_left := by decide +kernel

private def box27739_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27739Orientation.signs box27739_9_gram2_left 0 0 0 7 (114435481941835) true).map Grid.toRows)
private def box27739_9_gram3_right : Option (Grid 12) := box27739_9_gram3_rightRows.map Grid.ofRows
private theorem box27739_9_gram3_right_eq : splitChild? row27739Orientation.signs box27739_9_gram2_left 0 0 0 7 (114435481941835) true = box27739_9_gram3_right := by decide +kernel

private def box27739_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_9_gram3_left.bind (run row27739Orientation.signs 32 0xb082b07282b1b781b281827121b8b296b1a59265a165b184a184b59381939253615284718271b7219840954065ba915481939053b6219840b540954053106197b296b695b284b1849174915492539053b1527632b28182715271427150715341b290b170217043509740b5409540b3402130b0a4b084a0845074b08380739753765342534371407132707310))).map Grid.toRows)
private def box27739_9_gram4_run0 : Option (Grid 12) := box27739_9_gram4_run0Rows.map Grid.ofRows
private theorem box27739_9_gram4_run0_eq : (box27739_9_gram3_left.bind (run row27739Orientation.signs 32 0xb082b07282b1b781b281827121b8b296b1a59265a165b184a184b59381939253615284718271b7219840954065ba915481939053b6219840b540954053106197b296b695b284b1849174915492539053b1527632b28182715271427150715341b290b170217043509740b5409540b3402130b0a4b084a0845074b08380739753765342534371407132707310)) = box27739_9_gram4_run0 := by decide +kernel

private def box27739_9_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_9_gram4_run0.bind (run row27739Orientation.signs 32 0xb082b07282b1b781b281827121b8b296b1a59265a165b184a184b59381939253615284718271b7219840954065ba915481939053b6219840b540954053106197b296b695b284b18491749154))).map Grid.toRows)
private def box27739_9_gram4_run32 : Option (Grid 12) := box27739_9_gram4_run32Rows.map Grid.ofRows
private theorem box27739_9_gram4_run32_eq : (box27739_9_gram4_run0.bind (run row27739Orientation.signs 32 0xb082b07282b1b781b281827121b8b296b1a59265a165b184a184b59381939253615284718271b7219840954065ba915481939053b6219840b540954053106197b296b695b284b18491749154)) = box27739_9_gram4_run32 := by decide +kernel

private def box27739_9_gram4_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_9_gram4_run32.bind (run row27739Orientation.signs 6 0xb082b07282b1b781b2818271))).map Grid.toRows)
private def box27739_9_gram4_run64 : Option (Grid 12) := box27739_9_gram4_run64Rows.map Grid.ofRows
private theorem box27739_9_gram4_run64_eq : (box27739_9_gram4_run32.bind (run row27739Orientation.signs 6 0xb082b07282b1b781b2818271)) = box27739_9_gram4_run64 := by decide +kernel

private theorem box27739_9_gram4_run : box27739_9_gram3_left.bind (run row27739Orientation.signs 70 0xb082b07282b1b781b281827121b8b296b1a59265a165b184a184b59381939253615284718271b7219840954065ba915481939053b6219840b540954053106197b296b695b284b1849174915492539053b1527632b28182715271427150715341b290b170217043509740b5409540b3402130b0a4b084a0845074b08380739753765342534371407132707310) = box27739_9_gram4_run64 :=
  run_from_eq row27739Orientation.signs 32 38 0xb082b07282b1b781b281827121b8b296b1a59265a165b184a184b59381939253615284718271b7219840954065ba915481939053b6219840b540954053106197b296b695b284b1849174915492539053b1527632b28182715271427150715341b290b170217043509740b5409540b3402130b0a4b084a0845074b08380739753765342534371407132707310 box27739_9_gram4_run0_eq (run_from_eq row27739Orientation.signs 32 6 0xb082b07282b1b781b281827121b8b296b1a59265a165b184a184b59381939253615284718271b7219840954065ba915481939053b6219840b540954053106197b296b695b284b18491749154 box27739_9_gram4_run32_eq (box27739_9_gram4_run64_eq))

def box27739_9_gram4 : Tree 12 := .close 70 0xb082b07282b1b781b281827121b8b296b1a59265a165b184a184b59381939253615284718271b7219840954065ba915481939053b6219840b540954053106197b296b695b284b1849174915492539053b1527632b28182715271427150715341b290b170217043509740b5409540b3402130b0a4b084a0845074b08380739753765342534371407132707310
private theorem box27739_9_gram4_checked : box27739_9_gram4.checkToFrom row27739Orientation.signs (fun _ => false) box27739_9_gram3_left = true :=
  Tree.checkToFrom_close_eq box27739_9_gram4_run (by decide +kernel)

private def box27739_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_9_gram3_right.bind (run row27739Orientation.signs 10 0x9540905360535341403143509753437180715071))).map Grid.toRows)
private def box27739_9_gram5_run0 : Option (Grid 12) := box27739_9_gram5_run0Rows.map Grid.ofRows
private theorem box27739_9_gram5_run0_eq : (box27739_9_gram3_right.bind (run row27739Orientation.signs 10 0x9540905360535341403143509753437180715071)) = box27739_9_gram5_run0 := by decide +kernel

private theorem box27739_9_gram5_run : box27739_9_gram3_right.bind (run row27739Orientation.signs 10 0x9540905360535341403143509753437180715071) = box27739_9_gram5_run0 :=
  box27739_9_gram5_run0_eq

private def box27739_9_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27739Orientation.signs box27739_9_gram5_run0 0 0 0 7 (123009984315480) false).map Grid.toRows)
private def box27739_9_gram5_left : Option (Grid 12) := box27739_9_gram5_leftRows.map Grid.ofRows
private theorem box27739_9_gram5_left_eq : splitChild? row27739Orientation.signs box27739_9_gram5_run0 0 0 0 7 (123009984315480) false = box27739_9_gram5_left := by decide +kernel

private def box27739_9_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27739Orientation.signs box27739_9_gram5_run0 0 0 0 7 (123009984315480) true).map Grid.toRows)
private def box27739_9_gram5_right : Option (Grid 12) := box27739_9_gram5_rightRows.map Grid.ofRows
private theorem box27739_9_gram5_right_eq : splitChild? row27739Orientation.signs box27739_9_gram5_run0 0 0 0 7 (123009984315480) true = box27739_9_gram5_right := by decide +kernel

private def box27739_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_9_gram5_left.bind (run row27739Orientation.signs 31 0x328686a5a8b465a3653285718471827152715341862182702170a3402130862061a5a3956094a184a0848273817361738073653253714371407132707310))).map Grid.toRows)
private def box27739_9_gram6_run0 : Option (Grid 12) := box27739_9_gram6_run0Rows.map Grid.ofRows
private theorem box27739_9_gram6_run0_eq : (box27739_9_gram5_left.bind (run row27739Orientation.signs 31 0x328686a5a8b465a3653285718471827152715341862182702170a3402130862061a5a3956094a184a0848273817361738073653253714371407132707310)) = box27739_9_gram6_run0 := by decide +kernel

private theorem box27739_9_gram6_run : box27739_9_gram5_left.bind (run row27739Orientation.signs 31 0x328686a5a8b465a3653285718471827152715341862182702170a3402130862061a5a3956094a184a0848273817361738073653253714371407132707310) = box27739_9_gram6_run0 :=
  box27739_9_gram6_run0_eq

def box27739_9_gram6 : Tree 12 := .close 31 0x328686a5a8b465a3653285718471827152715341862182702170a3402130862061a5a3956094a184a0848273817361738073653253714371407132707310
private theorem box27739_9_gram6_checked : box27739_9_gram6.checkToFrom row27739Orientation.signs (fun _ => false) box27739_9_gram5_left = true :=
  Tree.checkToFrom_close_eq box27739_9_gram6_run (by decide +kernel)

private def box27739_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_9_gram5_right.bind (run row27739Orientation.signs 32 0x106360727681618786a56395617565ba6587857686a56095b6848671647165ba658786a5b684b5936153613286716471954065ba619786a5b69591742174b593905342709740954065bab695b593905365326132534140319540b38461732173425390538672763243715071327021707310))).map Grid.toRows)
private def box27739_9_gram7_run0 : Option (Grid 12) := box27739_9_gram7_run0Rows.map Grid.ofRows
private theorem box27739_9_gram7_run0_eq : (box27739_9_gram5_right.bind (run row27739Orientation.signs 32 0x106360727681618786a56395617565ba6587857686a56095b6848671647165ba658786a5b684b5936153613286716471954065ba619786a5b69591742174b593905342709740954065bab695b593905365326132534140319540b38461732173425390538672763243715071327021707310)) = box27739_9_gram7_run0 := by decide +kernel

private def box27739_9_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_9_gram7_run0.bind (run row27739Orientation.signs 25 0x106360727681618786a56395617565ba6587857686a56095b6848671647165ba658786a5b684b59361536132867164719540))).map Grid.toRows)
private def box27739_9_gram7_run32 : Option (Grid 12) := box27739_9_gram7_run32Rows.map Grid.ofRows
private theorem box27739_9_gram7_run32_eq : (box27739_9_gram7_run0.bind (run row27739Orientation.signs 25 0x106360727681618786a56395617565ba6587857686a56095b6848671647165ba658786a5b684b59361536132867164719540)) = box27739_9_gram7_run32 := by decide +kernel

private theorem box27739_9_gram7_run : box27739_9_gram5_right.bind (run row27739Orientation.signs 57 0x106360727681618786a56395617565ba6587857686a56095b6848671647165ba658786a5b684b5936153613286716471954065ba619786a5b69591742174b593905342709740954065bab695b593905365326132534140319540b38461732173425390538672763243715071327021707310) = box27739_9_gram7_run32 :=
  run_from_eq row27739Orientation.signs 32 25 0x106360727681618786a56395617565ba6587857686a56095b6848671647165ba658786a5b684b5936153613286716471954065ba619786a5b69591742174b593905342709740954065bab695b593905365326132534140319540b38461732173425390538672763243715071327021707310 box27739_9_gram7_run0_eq (box27739_9_gram7_run32_eq)

def box27739_9_gram7 : Tree 12 := .close 57 0x106360727681618786a56395617565ba6587857686a56095b6848671647165ba658786a5b684b5936153613286716471954065ba619786a5b69591742174b593905342709740954065bab695b593905365326132534140319540b38461732173425390538672763243715071327021707310
private theorem box27739_9_gram7_checked : box27739_9_gram7.checkToFrom row27739Orientation.signs (fun _ => false) box27739_9_gram5_right = true :=
  Tree.checkToFrom_close_eq box27739_9_gram7_run (by decide +kernel)

def box27739_9_gram5 : Tree 12 := .split 10 0x9540905360535341403143509753437180715071 0 7 (123009984315480) box27739_9_gram6 box27739_9_gram7
private theorem box27739_9_gram5_checked : box27739_9_gram5.checkToFrom row27739Orientation.signs (fun _ => false) box27739_9_gram3_right = true :=
  Tree.checkToFrom_split_eq box27739_9_gram5_run box27739_9_gram5_left_eq box27739_9_gram5_right_eq box27739_9_gram6_checked box27739_9_gram7_checked

def box27739_9_gram3 : Tree 12 := .split 0 0x0 0 7 (114435481941835) box27739_9_gram4 box27739_9_gram5
private theorem box27739_9_gram3_checked : box27739_9_gram3.checkToFrom row27739Orientation.signs (fun _ => false) box27739_9_gram2_left = true :=
  Tree.checkToFrom_split_eq box27739_9_gram3_run box27739_9_gram3_left_eq box27739_9_gram3_right_eq box27739_9_gram4_checked box27739_9_gram5_checked

private def box27739_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_9_gram2_right.bind (run row27739Orientation.signs 24 0x965353626352325065bab6956573527376325341b590325095407310b084b08390535371437180715071407170317310))).map Grid.toRows)
private def box27739_9_gram8_run0 : Option (Grid 12) := box27739_9_gram8_run0Rows.map Grid.ofRows
private theorem box27739_9_gram8_run0_eq : (box27739_9_gram2_right.bind (run row27739Orientation.signs 24 0x965353626352325065bab6956573527376325341b590325095407310b084b08390535371437180715071407170317310)) = box27739_9_gram8_run0 := by decide +kernel

private theorem box27739_9_gram8_run : box27739_9_gram2_right.bind (run row27739Orientation.signs 24 0x965353626352325065bab6956573527376325341b590325095407310b084b08390535371437180715071407170317310) = box27739_9_gram8_run0 :=
  box27739_9_gram8_run0_eq

def box27739_9_gram8 : Tree 12 := .close 24 0x965353626352325065bab6956573527376325341b590325095407310b084b08390535371437180715071407170317310
private theorem box27739_9_gram8_checked : box27739_9_gram8.checkToFrom row27739Orientation.signs (fun _ => false) box27739_9_gram2_right = true :=
  Tree.checkToFrom_close_eq box27739_9_gram8_run (by decide +kernel)

def box27739_9_gram2 : Tree 12 := .split 5 0xb3844350905380715071 0 7 (131584486689125) box27739_9_gram3 box27739_9_gram8
private theorem box27739_9_gram2_checked : box27739_9_gram2.checkToFrom row27739Orientation.signs (fun _ => false) box27739_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box27739_9_gram2_run box27739_9_gram2_left_eq box27739_9_gram2_right_eq box27739_9_gram3_checked box27739_9_gram8_checked

def box27739_9_gram0 : Tree 12 := .split 12 0x32107395a8b4b18470546152a05285718471854150212150 0 7 (97286477194545) box27739_9_gram1 box27739_9_gram2
private theorem box27739_9_gram0_checked : box27739_9_gram0.checkToFrom row27739Orientation.signs (fun _ => false) box27739_9_start = true :=
  Tree.checkToFrom_split_eq box27739_9_gram0_run box27739_9_gram0_left_eq box27739_9_gram0_right_eq box27739_9_gram1_checked box27739_9_gram2_checked

def box27739_9 : CoherenceTree 12 := .box box27739_9_gram0

theorem box27739_9_checked : box27739_9.withAngles row27739Pattern row27739Orientation.signs row27739Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27739Pattern) (s := row27739Orientation.signs) (cuts := row27739Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box27739_9_gram0)
    box27739_9_start_eq box27739_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
