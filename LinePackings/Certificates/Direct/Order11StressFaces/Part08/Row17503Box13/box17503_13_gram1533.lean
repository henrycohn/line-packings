module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box13.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box13.Bounds

/-! # Gram checks for row 17503 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_13_gram1533_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1532_left.bind (run row17503Orientation.signs 1 0xa031))).map Grid.toRows)
private def box17503_13_gram1533_run0 : Option (Grid 11) := box17503_13_gram1533_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1533_run0_eq : (box17503_13_gram1532_left.bind (run row17503Orientation.signs 1 0xa031)) = box17503_13_gram1533_run0 := by decide +kernel

private theorem box17503_13_gram1533_run : box17503_13_gram1532_left.bind (run row17503Orientation.signs 1 0xa031) = box17503_13_gram1533_run0 :=
  box17503_13_gram1533_run0_eq

private def box17503_13_gram1533_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1533_run0 0 0 8 10 (-88835589508002) false).map Grid.toRows)
private def box17503_13_gram1533_left : Option (Grid 11) := box17503_13_gram1533_leftRows.map Grid.ofRows
private theorem box17503_13_gram1533_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1533_run0 0 0 8 10 (-88835589508002) false = box17503_13_gram1533_left := by decide +kernel

private def box17503_13_gram1533_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1533_run0 0 0 8 10 (-88835589508002) true).map Grid.toRows)
private def box17503_13_gram1533_right : Option (Grid 11) := box17503_13_gram1533_rightRows.map Grid.ofRows
private theorem box17503_13_gram1533_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1533_run0 0 0 8 10 (-88835589508002) true = box17503_13_gram1533_right := by decide +kernel

private def box17503_13_gram1534_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1533_left.bind (run row17503Orientation.signs 4 0x90319381a94191a8))).map Grid.toRows)
private def box17503_13_gram1534_run0 : Option (Grid 11) := box17503_13_gram1534_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1534_run0_eq : (box17503_13_gram1533_left.bind (run row17503Orientation.signs 4 0x90319381a94191a8)) = box17503_13_gram1534_run0 := by decide +kernel

private theorem box17503_13_gram1534_run : box17503_13_gram1533_left.bind (run row17503Orientation.signs 4 0x90319381a94191a8) = box17503_13_gram1534_run0 :=
  box17503_13_gram1534_run0_eq

private def box17503_13_gram1534_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1534_run0 0 0 1 8 (164169362333132) false).map Grid.toRows)
private def box17503_13_gram1534_left : Option (Grid 11) := box17503_13_gram1534_leftRows.map Grid.ofRows
private theorem box17503_13_gram1534_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1534_run0 0 0 1 8 (164169362333132) false = box17503_13_gram1534_left := by decide +kernel

private def box17503_13_gram1534_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1534_run0 0 0 1 8 (164169362333132) true).map Grid.toRows)
private def box17503_13_gram1534_right : Option (Grid 11) := box17503_13_gram1534_rightRows.map Grid.ofRows
private theorem box17503_13_gram1534_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1534_run0 0 0 1 8 (164169362333132) true = box17503_13_gram1534_right := by decide +kernel

private def box17503_13_gram1535_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1534_left.bind (run row17503Orientation.signs 8 0xa28582a0954354a14381a251215053a851a850a89381a0818031))).map Grid.toRows)
private def box17503_13_gram1535_run0 : Option (Grid 11) := box17503_13_gram1535_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1535_run0_eq : (box17503_13_gram1534_left.bind (run row17503Orientation.signs 8 0xa28582a0954354a14381a251215053a851a850a89381a0818031)) = box17503_13_gram1535_run0 := by decide +kernel

private def box17503_13_gram1535_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1535_run0.bind (run row17503Orientation.signs 5 0xa28582a0954354a14381))).map Grid.toRows)
private def box17503_13_gram1535_run8 : Option (Grid 11) := box17503_13_gram1535_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1535_run8_eq : (box17503_13_gram1535_run0.bind (run row17503Orientation.signs 5 0xa28582a0954354a14381)) = box17503_13_gram1535_run8 := by decide +kernel

private theorem box17503_13_gram1535_run : box17503_13_gram1534_left.bind (run row17503Orientation.signs 13 0xa28582a0954354a14381a251215053a851a850a89381a0818031) = box17503_13_gram1535_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0xa28582a0954354a14381a251215053a851a850a89381a0818031 box17503_13_gram1535_run0_eq (box17503_13_gram1535_run8_eq)

private def box17503_13_gram1535_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1535_run8 0 0 1 10 (132157911031555) false).map Grid.toRows)
private def box17503_13_gram1535_left : Option (Grid 11) := box17503_13_gram1535_leftRows.map Grid.ofRows
private theorem box17503_13_gram1535_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1535_run8 0 0 1 10 (132157911031555) false = box17503_13_gram1535_left := by decide +kernel

private def box17503_13_gram1535_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1535_run8 0 0 1 10 (132157911031555) true).map Grid.toRows)
private def box17503_13_gram1535_right : Option (Grid 11) := box17503_13_gram1535_rightRows.map Grid.ofRows
private theorem box17503_13_gram1535_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1535_run8 0 0 1 10 (132157911031555) true = box17503_13_gram1535_right := by decide +kernel

private def box17503_13_gram1536_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1535_left.bind (run row17503Orientation.signs 8 0x2084825454a3429340a1a3819381a841a341a0418041849032409140913043104210409890a2905292a121a0a285a94395434381425182a053a89184908484a140a1a381a08121a0))).map Grid.toRows)
private def box17503_13_gram1536_run0 : Option (Grid 11) := box17503_13_gram1536_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1536_run0_eq : (box17503_13_gram1535_left.bind (run row17503Orientation.signs 8 0x2084825454a3429340a1a3819381a841a341a0418041849032409140913043104210409890a2905292a121a0a285a94395434381425182a053a89184908484a140a1a381a08121a0)) = box17503_13_gram1536_run0 := by decide +kernel

private def box17503_13_gram1536_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1536_run0.bind (run row17503Orientation.signs 8 0x2084825454a3429340a1a3819381a841a341a0418041849032409140913043104210409890a2905292a121a0a285a94395434381425182a0))).map Grid.toRows)
private def box17503_13_gram1536_run8 : Option (Grid 11) := box17503_13_gram1536_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1536_run8_eq : (box17503_13_gram1536_run0.bind (run row17503Orientation.signs 8 0x2084825454a3429340a1a3819381a841a341a0418041849032409140913043104210409890a2905292a121a0a285a94395434381425182a0)) = box17503_13_gram1536_run8 := by decide +kernel

private def box17503_13_gram1536_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1536_run8.bind (run row17503Orientation.signs 8 0x2084825454a3429340a1a3819381a841a341a0418041849032409140913043104210409890a29052))).map Grid.toRows)
private def box17503_13_gram1536_run16 : Option (Grid 11) := box17503_13_gram1536_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1536_run16_eq : (box17503_13_gram1536_run8.bind (run row17503Orientation.signs 8 0x2084825454a3429340a1a3819381a841a341a0418041849032409140913043104210409890a29052)) = box17503_13_gram1536_run16 := by decide +kernel

private def box17503_13_gram1536_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1536_run16.bind (run row17503Orientation.signs 8 0x2084825454a3429340a1a3819381a841a341a04180418490))).map Grid.toRows)
private def box17503_13_gram1536_run24 : Option (Grid 11) := box17503_13_gram1536_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1536_run24_eq : (box17503_13_gram1536_run16.bind (run row17503Orientation.signs 8 0x2084825454a3429340a1a3819381a841a341a04180418490)) = box17503_13_gram1536_run24 := by decide +kernel

private def box17503_13_gram1536_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1536_run24.bind (run row17503Orientation.signs 4 0x2084825454a34293))).map Grid.toRows)
private def box17503_13_gram1536_run32 : Option (Grid 11) := box17503_13_gram1536_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1536_run32_eq : (box17503_13_gram1536_run24.bind (run row17503Orientation.signs 4 0x2084825454a34293)) = box17503_13_gram1536_run32 := by decide +kernel

private theorem box17503_13_gram1536_run : box17503_13_gram1535_left.bind (run row17503Orientation.signs 36 0x2084825454a3429340a1a3819381a841a341a0418041849032409140913043104210409890a2905292a121a0a285a94395434381425182a053a89184908484a140a1a381a08121a0) = box17503_13_gram1536_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x2084825454a3429340a1a3819381a841a341a0418041849032409140913043104210409890a2905292a121a0a285a94395434381425182a053a89184908484a140a1a381a08121a0 box17503_13_gram1536_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x2084825454a3429340a1a3819381a841a341a0418041849032409140913043104210409890a2905292a121a0a285a94395434381425182a0 box17503_13_gram1536_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x2084825454a3429340a1a3819381a841a341a0418041849032409140913043104210409890a29052 box17503_13_gram1536_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x2084825454a3429340a1a3819381a841a341a04180418490 box17503_13_gram1536_run24_eq (box17503_13_gram1536_run32_eq))))

def box17503_13_gram1536 : Tree 11 := .close 36 0x2084825454a3429340a1a3819381a841a341a0418041849032409140913043104210409890a2905292a121a0a285a94395434381425182a053a89184908484a140a1a381a08121a0
private theorem box17503_13_gram1536_checked : box17503_13_gram1536.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1535_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1536_run (by decide +kernel)

private def box17503_13_gram1537_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1535_right.bind (run row17503Orientation.signs 4 0x438182a091a484a1))).map Grid.toRows)
private def box17503_13_gram1537_run0 : Option (Grid 11) := box17503_13_gram1537_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1537_run0_eq : (box17503_13_gram1535_right.bind (run row17503Orientation.signs 4 0x438182a091a484a1)) = box17503_13_gram1537_run0 := by decide +kernel

private theorem box17503_13_gram1537_run : box17503_13_gram1535_right.bind (run row17503Orientation.signs 4 0x438182a091a484a1) = box17503_13_gram1537_run0 :=
  box17503_13_gram1537_run0_eq

private def box17503_13_gram1537_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1537_run0 0 0 8 10 (-95024492582796) false).map Grid.toRows)
private def box17503_13_gram1537_left : Option (Grid 11) := box17503_13_gram1537_leftRows.map Grid.ofRows
private theorem box17503_13_gram1537_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1537_run0 0 0 8 10 (-95024492582796) false = box17503_13_gram1537_left := by decide +kernel

private def box17503_13_gram1537_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1537_run0 0 0 8 10 (-95024492582796) true).map Grid.toRows)
private def box17503_13_gram1537_right : Option (Grid 11) := box17503_13_gram1537_rightRows.map Grid.ofRows
private theorem box17503_13_gram1537_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1537_run0 0 0 8 10 (-95024492582796) true = box17503_13_gram1537_right := by decide +kernel

private def box17503_13_gram1538_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1537_left.bind (run row17503Orientation.signs 8 0x321032a993a82197729692767183976297a187a192a1a25172512130321072967183a94387a175a192a1978193814381325121a053a891a851a8a28587a37183a94387a184a1a3819381a081))).map Grid.toRows)
private def box17503_13_gram1538_run0 : Option (Grid 11) := box17503_13_gram1538_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1538_run0_eq : (box17503_13_gram1537_left.bind (run row17503Orientation.signs 8 0x321032a993a82197729692767183976297a187a192a1a25172512130321072967183a94387a175a192a1978193814381325121a053a891a851a8a28587a37183a94387a184a1a3819381a081)) = box17503_13_gram1538_run0 := by decide +kernel

private def box17503_13_gram1538_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1538_run0.bind (run row17503Orientation.signs 8 0x321032a993a82197729692767183976297a187a192a1a25172512130321072967183a94387a175a192a1978193814381325121a053a891a851a8a285))).map Grid.toRows)
private def box17503_13_gram1538_run8 : Option (Grid 11) := box17503_13_gram1538_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1538_run8_eq : (box17503_13_gram1538_run0.bind (run row17503Orientation.signs 8 0x321032a993a82197729692767183976297a187a192a1a25172512130321072967183a94387a175a192a1978193814381325121a053a891a851a8a285)) = box17503_13_gram1538_run8 := by decide +kernel

private def box17503_13_gram1538_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1538_run8.bind (run row17503Orientation.signs 8 0x321032a993a82197729692767183976297a187a192a1a25172512130321072967183a94387a175a192a19781))).map Grid.toRows)
private def box17503_13_gram1538_run16 : Option (Grid 11) := box17503_13_gram1538_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1538_run16_eq : (box17503_13_gram1538_run8.bind (run row17503Orientation.signs 8 0x321032a993a82197729692767183976297a187a192a1a25172512130321072967183a94387a175a192a19781)) = box17503_13_gram1538_run16 := by decide +kernel

private def box17503_13_gram1538_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1538_run16.bind (run row17503Orientation.signs 8 0x321032a993a82197729692767183976297a187a192a1a25172512130))).map Grid.toRows)
private def box17503_13_gram1538_run24 : Option (Grid 11) := box17503_13_gram1538_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1538_run24_eq : (box17503_13_gram1538_run16.bind (run row17503Orientation.signs 8 0x321032a993a82197729692767183976297a187a192a1a25172512130)) = box17503_13_gram1538_run24 := by decide +kernel

private def box17503_13_gram1538_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1538_run24.bind (run row17503Orientation.signs 6 0x321032a993a8219772969276))).map Grid.toRows)
private def box17503_13_gram1538_run32 : Option (Grid 11) := box17503_13_gram1538_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1538_run32_eq : (box17503_13_gram1538_run24.bind (run row17503Orientation.signs 6 0x321032a993a8219772969276)) = box17503_13_gram1538_run32 := by decide +kernel

private theorem box17503_13_gram1538_run : box17503_13_gram1537_left.bind (run row17503Orientation.signs 38 0x321032a993a82197729692767183976297a187a192a1a25172512130321072967183a94387a175a192a1978193814381325121a053a891a851a8a28587a37183a94387a184a1a3819381a081) = box17503_13_gram1538_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x321032a993a82197729692767183976297a187a192a1a25172512130321072967183a94387a175a192a1978193814381325121a053a891a851a8a28587a37183a94387a184a1a3819381a081 box17503_13_gram1538_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x321032a993a82197729692767183976297a187a192a1a25172512130321072967183a94387a175a192a1978193814381325121a053a891a851a8a285 box17503_13_gram1538_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x321032a993a82197729692767183976297a187a192a1a25172512130321072967183a94387a175a192a19781 box17503_13_gram1538_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x321032a993a82197729692767183976297a187a192a1a25172512130 box17503_13_gram1538_run24_eq (box17503_13_gram1538_run32_eq))))

def box17503_13_gram1538 : Tree 11 := .close 38 0x321032a993a82197729692767183976297a187a192a1a25172512130321072967183a94387a175a192a1978193814381325121a053a891a851a8a28587a37183a94387a184a1a3819381a081
private theorem box17503_13_gram1538_checked : box17503_13_gram1538.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1537_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1538_run (by decide +kernel)

private def box17503_13_gram1539_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1537_right.bind (run row17503Orientation.signs 8 0x809490a2905292a1a25150212130321032a993a8a285a943438182a021a093a851a850a8a94384a140a1a381a081))).map Grid.toRows)
private def box17503_13_gram1539_run0 : Option (Grid 11) := box17503_13_gram1539_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1539_run0_eq : (box17503_13_gram1537_right.bind (run row17503Orientation.signs 8 0x809490a2905292a1a25150212130321032a993a8a285a943438182a021a093a851a850a8a94384a140a1a381a081)) = box17503_13_gram1539_run0 := by decide +kernel

private def box17503_13_gram1539_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1539_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a25150212130321032a993a8a285a943438182a021a0))).map Grid.toRows)
private def box17503_13_gram1539_run8 : Option (Grid 11) := box17503_13_gram1539_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1539_run8_eq : (box17503_13_gram1539_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a25150212130321032a993a8a285a943438182a021a0)) = box17503_13_gram1539_run8 := by decide +kernel

private def box17503_13_gram1539_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1539_run8.bind (run row17503Orientation.signs 7 0x809490a2905292a1a25150212130))).map Grid.toRows)
private def box17503_13_gram1539_run16 : Option (Grid 11) := box17503_13_gram1539_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1539_run16_eq : (box17503_13_gram1539_run8.bind (run row17503Orientation.signs 7 0x809490a2905292a1a25150212130)) = box17503_13_gram1539_run16 := by decide +kernel

private theorem box17503_13_gram1539_run : box17503_13_gram1537_right.bind (run row17503Orientation.signs 23 0x809490a2905292a1a25150212130321032a993a8a285a943438182a021a093a851a850a8a94384a140a1a381a081) = box17503_13_gram1539_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x809490a2905292a1a25150212130321032a993a8a285a943438182a021a093a851a850a8a94384a140a1a381a081 box17503_13_gram1539_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x809490a2905292a1a25150212130321032a993a8a285a943438182a021a0 box17503_13_gram1539_run8_eq (box17503_13_gram1539_run16_eq))

def box17503_13_gram1539 : Tree 11 := .close 23 0x809490a2905292a1a25150212130321032a993a8a285a943438182a021a093a851a850a8a94384a140a1a381a081
private theorem box17503_13_gram1539_checked : box17503_13_gram1539.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1537_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1539_run (by decide +kernel)

def box17503_13_gram1537 : Tree 11 := .split 4 0x438182a091a484a1 8 10 (-95024492582796) box17503_13_gram1538 box17503_13_gram1539
private theorem box17503_13_gram1537_checked : box17503_13_gram1537.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1535_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1537_run box17503_13_gram1537_left_eq box17503_13_gram1537_right_eq box17503_13_gram1538_checked box17503_13_gram1539_checked

def box17503_13_gram1535 : Tree 11 := .split 13 0xa28582a0954354a14381a251215053a851a850a89381a0818031 1 10 (132157911031555) box17503_13_gram1536 box17503_13_gram1537
private theorem box17503_13_gram1535_checked : box17503_13_gram1535.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1534_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1535_run box17503_13_gram1535_left_eq box17503_13_gram1535_right_eq box17503_13_gram1536_checked box17503_13_gram1537_checked

private def box17503_13_gram1540_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1534_right.bind (run row17503Orientation.signs 8 0x954354a1938153a891a851a850a1a3814381a08184318031))).map Grid.toRows)
private def box17503_13_gram1540_run0 : Option (Grid 11) := box17503_13_gram1540_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1540_run0_eq : (box17503_13_gram1534_right.bind (run row17503Orientation.signs 8 0x954354a1938153a891a851a850a1a3814381a08184318031)) = box17503_13_gram1540_run0 := by decide +kernel

private def box17503_13_gram1540_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1540_run0.bind (run row17503Orientation.signs 4 0x954354a1938153a8))).map Grid.toRows)
private def box17503_13_gram1540_run8 : Option (Grid 11) := box17503_13_gram1540_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1540_run8_eq : (box17503_13_gram1540_run0.bind (run row17503Orientation.signs 4 0x954354a1938153a8)) = box17503_13_gram1540_run8 := by decide +kernel

private theorem box17503_13_gram1540_run : box17503_13_gram1534_right.bind (run row17503Orientation.signs 12 0x954354a1938153a891a851a850a1a3814381a08184318031) = box17503_13_gram1540_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x954354a1938153a891a851a850a1a3814381a08184318031 box17503_13_gram1540_run0_eq (box17503_13_gram1540_run8_eq)

private def box17503_13_gram1540_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1540_run8 0 0 1 10 (132157911031555) false).map Grid.toRows)
private def box17503_13_gram1540_left : Option (Grid 11) := box17503_13_gram1540_leftRows.map Grid.ofRows
private theorem box17503_13_gram1540_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1540_run8 0 0 1 10 (132157911031555) false = box17503_13_gram1540_left := by decide +kernel

private def box17503_13_gram1540_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1540_run8 0 0 1 10 (132157911031555) true).map Grid.toRows)
private def box17503_13_gram1540_right : Option (Grid 11) := box17503_13_gram1540_rightRows.map Grid.ofRows
private theorem box17503_13_gram1540_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1540_run8 0 0 1 10 (132157911031555) true = box17503_13_gram1540_right := by decide +kernel

private def box17503_13_gram1541_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1540_left.bind (run row17503Orientation.signs 5 0xa081a251a03151a8a381))).map Grid.toRows)
private def box17503_13_gram1541_run0 : Option (Grid 11) := box17503_13_gram1541_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1541_run0_eq : (box17503_13_gram1540_left.bind (run row17503Orientation.signs 5 0xa081a251a03151a8a381)) = box17503_13_gram1541_run0 := by decide +kernel

private theorem box17503_13_gram1541_run : box17503_13_gram1540_left.bind (run row17503Orientation.signs 5 0xa081a251a03151a8a381) = box17503_13_gram1541_run0 :=
  box17503_13_gram1541_run0_eq

private def box17503_13_gram1541_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1541_run0 0 0 8 10 (-95024492582796) false).map Grid.toRows)
private def box17503_13_gram1541_left : Option (Grid 11) := box17503_13_gram1541_leftRows.map Grid.ofRows
private theorem box17503_13_gram1541_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1541_run0 0 0 8 10 (-95024492582796) false = box17503_13_gram1541_left := by decide +kernel

private def box17503_13_gram1541_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1541_run0 0 0 8 10 (-95024492582796) true).map Grid.toRows)
private def box17503_13_gram1541_right : Option (Grid 11) := box17503_13_gram1541_rightRows.map Grid.ofRows
private theorem box17503_13_gram1541_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1541_run0 0 0 8 10 (-95024492582796) true = box17503_13_gram1541_right := by decide +kernel

private def box17503_13_gram1542_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1541_left.bind (run row17503Orientation.signs 8 0x2176619464536372615265717261652191802130612032107296619465929052605292a1a2517251325150212130321064a995a875a154a1908143513251a94121a053a891a851a850a8718387a1a381a081a25121a0))).map Grid.toRows)
private def box17503_13_gram1542_run0 : Option (Grid 11) := box17503_13_gram1542_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1542_run0_eq : (box17503_13_gram1541_left.bind (run row17503Orientation.signs 8 0x2176619464536372615265717261652191802130612032107296619465929052605292a1a2517251325150212130321064a995a875a154a1908143513251a94121a053a891a851a850a8718387a1a381a081a25121a0)) = box17503_13_gram1542_run0 := by decide +kernel

private def box17503_13_gram1542_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1542_run0.bind (run row17503Orientation.signs 8 0x2176619464536372615265717261652191802130612032107296619465929052605292a1a2517251325150212130321064a995a875a154a1908143513251a94121a053a891a8))).map Grid.toRows)
private def box17503_13_gram1542_run8 : Option (Grid 11) := box17503_13_gram1542_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1542_run8_eq : (box17503_13_gram1542_run0.bind (run row17503Orientation.signs 8 0x2176619464536372615265717261652191802130612032107296619465929052605292a1a2517251325150212130321064a995a875a154a1908143513251a94121a053a891a8)) = box17503_13_gram1542_run8 := by decide +kernel

private def box17503_13_gram1542_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1542_run8.bind (run row17503Orientation.signs 8 0x2176619464536372615265717261652191802130612032107296619465929052605292a1a2517251325150212130321064a995a875a1))).map Grid.toRows)
private def box17503_13_gram1542_run16 : Option (Grid 11) := box17503_13_gram1542_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1542_run16_eq : (box17503_13_gram1542_run8.bind (run row17503Orientation.signs 8 0x2176619464536372615265717261652191802130612032107296619465929052605292a1a2517251325150212130321064a995a875a1)) = box17503_13_gram1542_run16 := by decide +kernel

private def box17503_13_gram1542_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1542_run16.bind (run row17503Orientation.signs 8 0x2176619464536372615265717261652191802130612032107296619465929052605292a1a251))).map Grid.toRows)
private def box17503_13_gram1542_run24 : Option (Grid 11) := box17503_13_gram1542_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1542_run24_eq : (box17503_13_gram1542_run16.bind (run row17503Orientation.signs 8 0x2176619464536372615265717261652191802130612032107296619465929052605292a1a251)) = box17503_13_gram1542_run24 := by decide +kernel

private def box17503_13_gram1542_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1542_run24.bind (run row17503Orientation.signs 8 0x21766194645363726152657172616521918021306120))).map Grid.toRows)
private def box17503_13_gram1542_run32 : Option (Grid 11) := box17503_13_gram1542_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1542_run32_eq : (box17503_13_gram1542_run24.bind (run row17503Orientation.signs 8 0x21766194645363726152657172616521918021306120)) = box17503_13_gram1542_run32 := by decide +kernel

private def box17503_13_gram1542_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1542_run32.bind (run row17503Orientation.signs 3 0x217661946453))).map Grid.toRows)
private def box17503_13_gram1542_run40 : Option (Grid 11) := box17503_13_gram1542_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1542_run40_eq : (box17503_13_gram1542_run32.bind (run row17503Orientation.signs 3 0x217661946453)) = box17503_13_gram1542_run40 := by decide +kernel

private theorem box17503_13_gram1542_run : box17503_13_gram1541_left.bind (run row17503Orientation.signs 43 0x2176619464536372615265717261652191802130612032107296619465929052605292a1a2517251325150212130321064a995a875a154a1908143513251a94121a053a891a851a850a8718387a1a381a081a25121a0) = box17503_13_gram1542_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0x2176619464536372615265717261652191802130612032107296619465929052605292a1a2517251325150212130321064a995a875a154a1908143513251a94121a053a891a851a850a8718387a1a381a081a25121a0 box17503_13_gram1542_run0_eq (run_from_eq row17503Orientation.signs 8 27 0x2176619464536372615265717261652191802130612032107296619465929052605292a1a2517251325150212130321064a995a875a154a1908143513251a94121a053a891a8 box17503_13_gram1542_run8_eq (run_from_eq row17503Orientation.signs 8 19 0x2176619464536372615265717261652191802130612032107296619465929052605292a1a2517251325150212130321064a995a875a1 box17503_13_gram1542_run16_eq (run_from_eq row17503Orientation.signs 8 11 0x2176619464536372615265717261652191802130612032107296619465929052605292a1a251 box17503_13_gram1542_run24_eq (run_from_eq row17503Orientation.signs 8 3 0x21766194645363726152657172616521918021306120 box17503_13_gram1542_run32_eq (box17503_13_gram1542_run40_eq)))))

def box17503_13_gram1542 : Tree 11 := .close 43 0x2176619464536372615265717261652191802130612032107296619465929052605292a1a2517251325150212130321064a995a875a154a1908143513251a94121a053a891a851a850a8718387a1a381a081a25121a0
private theorem box17503_13_gram1542_checked : box17503_13_gram1542.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1541_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1542_run (by decide +kernel)

private def box17503_13_gram1543_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1541_right.bind (run row17503Orientation.signs 8 0x21766194645363726152652121306120321032a8729682a5829561946592976297a192a1a251725191802130321064a995a87183a9439052605287a175a192a1a251325150212130321095a893a87183a94387a154a143819081325121a053a851a850a887a384a1a381a081a25121a0))).map Grid.toRows)
private def box17503_13_gram1543_run0 : Option (Grid 11) := box17503_13_gram1543_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1543_run0_eq : (box17503_13_gram1541_right.bind (run row17503Orientation.signs 8 0x21766194645363726152652121306120321032a8729682a5829561946592976297a192a1a251725191802130321064a995a87183a9439052605287a175a192a1a251325150212130321095a893a87183a94387a154a143819081325121a053a851a850a887a384a1a381a081a25121a0)) = box17503_13_gram1543_run0 := by decide +kernel

private def box17503_13_gram1543_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1543_run0.bind (run row17503Orientation.signs 8 0x21766194645363726152652121306120321032a8729682a5829561946592976297a192a1a251725191802130321064a995a87183a9439052605287a175a192a1a251325150212130321095a893a87183a94387a154a143819081325121a053a8))).map Grid.toRows)
private def box17503_13_gram1543_run8 : Option (Grid 11) := box17503_13_gram1543_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1543_run8_eq : (box17503_13_gram1543_run0.bind (run row17503Orientation.signs 8 0x21766194645363726152652121306120321032a8729682a5829561946592976297a192a1a251725191802130321064a995a87183a9439052605287a175a192a1a251325150212130321095a893a87183a94387a154a143819081325121a053a8)) = box17503_13_gram1543_run8 := by decide +kernel

private def box17503_13_gram1543_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1543_run8.bind (run row17503Orientation.signs 8 0x21766194645363726152652121306120321032a8729682a5829561946592976297a192a1a251725191802130321064a995a87183a9439052605287a175a192a1a251325150212130321095a893a87183))).map Grid.toRows)
private def box17503_13_gram1543_run16 : Option (Grid 11) := box17503_13_gram1543_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1543_run16_eq : (box17503_13_gram1543_run8.bind (run row17503Orientation.signs 8 0x21766194645363726152652121306120321032a8729682a5829561946592976297a192a1a251725191802130321064a995a87183a9439052605287a175a192a1a251325150212130321095a893a87183)) = box17503_13_gram1543_run16 := by decide +kernel

private def box17503_13_gram1543_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1543_run16.bind (run row17503Orientation.signs 8 0x21766194645363726152652121306120321032a8729682a5829561946592976297a192a1a251725191802130321064a995a87183a9439052605287a175a192a1))).map Grid.toRows)
private def box17503_13_gram1543_run24 : Option (Grid 11) := box17503_13_gram1543_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1543_run24_eq : (box17503_13_gram1543_run16.bind (run row17503Orientation.signs 8 0x21766194645363726152652121306120321032a8729682a5829561946592976297a192a1a251725191802130321064a995a87183a9439052605287a175a192a1)) = box17503_13_gram1543_run24 := by decide +kernel

private def box17503_13_gram1543_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1543_run24.bind (run row17503Orientation.signs 8 0x21766194645363726152652121306120321032a8729682a5829561946592976297a192a1a251725191802130321064a9))).map Grid.toRows)
private def box17503_13_gram1543_run32 : Option (Grid 11) := box17503_13_gram1543_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1543_run32_eq : (box17503_13_gram1543_run24.bind (run row17503Orientation.signs 8 0x21766194645363726152652121306120321032a8729682a5829561946592976297a192a1a251725191802130321064a9)) = box17503_13_gram1543_run32 := by decide +kernel

private def box17503_13_gram1543_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1543_run32.bind (run row17503Orientation.signs 8 0x21766194645363726152652121306120321032a8729682a58295619465929762))).map Grid.toRows)
private def box17503_13_gram1543_run40 : Option (Grid 11) := box17503_13_gram1543_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1543_run40_eq : (box17503_13_gram1543_run32.bind (run row17503Orientation.signs 8 0x21766194645363726152652121306120321032a8729682a58295619465929762)) = box17503_13_gram1543_run40 := by decide +kernel

private def box17503_13_gram1543_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1543_run40.bind (run row17503Orientation.signs 8 0x21766194645363726152652121306120))).map Grid.toRows)
private def box17503_13_gram1543_run48 : Option (Grid 11) := box17503_13_gram1543_run48Rows.map Grid.ofRows
private theorem box17503_13_gram1543_run48_eq : (box17503_13_gram1543_run40.bind (run row17503Orientation.signs 8 0x21766194645363726152652121306120)) = box17503_13_gram1543_run48 := by decide +kernel

private theorem box17503_13_gram1543_run : box17503_13_gram1541_right.bind (run row17503Orientation.signs 56 0x21766194645363726152652121306120321032a8729682a5829561946592976297a192a1a251725191802130321064a995a87183a9439052605287a175a192a1a251325150212130321095a893a87183a94387a154a143819081325121a053a851a850a887a384a1a381a081a25121a0) = box17503_13_gram1543_run48 :=
  run_from_eq row17503Orientation.signs 8 48 0x21766194645363726152652121306120321032a8729682a5829561946592976297a192a1a251725191802130321064a995a87183a9439052605287a175a192a1a251325150212130321095a893a87183a94387a154a143819081325121a053a851a850a887a384a1a381a081a25121a0 box17503_13_gram1543_run0_eq (run_from_eq row17503Orientation.signs 8 40 0x21766194645363726152652121306120321032a8729682a5829561946592976297a192a1a251725191802130321064a995a87183a9439052605287a175a192a1a251325150212130321095a893a87183a94387a154a143819081325121a053a8 box17503_13_gram1543_run8_eq (run_from_eq row17503Orientation.signs 8 32 0x21766194645363726152652121306120321032a8729682a5829561946592976297a192a1a251725191802130321064a995a87183a9439052605287a175a192a1a251325150212130321095a893a87183 box17503_13_gram1543_run16_eq (run_from_eq row17503Orientation.signs 8 24 0x21766194645363726152652121306120321032a8729682a5829561946592976297a192a1a251725191802130321064a995a87183a9439052605287a175a192a1 box17503_13_gram1543_run24_eq (run_from_eq row17503Orientation.signs 8 16 0x21766194645363726152652121306120321032a8729682a5829561946592976297a192a1a251725191802130321064a9 box17503_13_gram1543_run32_eq (run_from_eq row17503Orientation.signs 8 8 0x21766194645363726152652121306120321032a8729682a58295619465929762 box17503_13_gram1543_run40_eq (box17503_13_gram1543_run48_eq))))))

def box17503_13_gram1543 : Tree 11 := .close 56 0x21766194645363726152652121306120321032a8729682a5829561946592976297a192a1a251725191802130321064a995a87183a9439052605287a175a192a1a251325150212130321095a893a87183a94387a154a143819081325121a053a851a850a887a384a1a381a081a25121a0
private theorem box17503_13_gram1543_checked : box17503_13_gram1543.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1541_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1543_run (by decide +kernel)

def box17503_13_gram1541 : Tree 11 := .split 5 0xa081a251a03151a8a381 8 10 (-95024492582796) box17503_13_gram1542 box17503_13_gram1543
private theorem box17503_13_gram1541_checked : box17503_13_gram1541.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1540_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1541_run box17503_13_gram1541_left_eq box17503_13_gram1541_right_eq box17503_13_gram1542_checked box17503_13_gram1543_checked

private def box17503_13_gram1544_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1540_right.bind (run row17503Orientation.signs 8 0xa25164a95198a941215095a891a851a850a891a4718387a1a081a941a031))).map Grid.toRows)
private def box17503_13_gram1544_run0 : Option (Grid 11) := box17503_13_gram1544_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1544_run0_eq : (box17503_13_gram1540_right.bind (run row17503Orientation.signs 8 0xa25164a95198a941215095a891a851a850a891a4718387a1a081a941a031)) = box17503_13_gram1544_run0 := by decide +kernel

private def box17503_13_gram1544_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1544_run0.bind (run row17503Orientation.signs 7 0xa25164a95198a941215095a891a8))).map Grid.toRows)
private def box17503_13_gram1544_run8 : Option (Grid 11) := box17503_13_gram1544_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1544_run8_eq : (box17503_13_gram1544_run0.bind (run row17503Orientation.signs 7 0xa25164a95198a941215095a891a8)) = box17503_13_gram1544_run8 := by decide +kernel

private theorem box17503_13_gram1544_run : box17503_13_gram1540_right.bind (run row17503Orientation.signs 15 0xa25164a95198a941215095a891a851a850a891a4718387a1a081a941a031) = box17503_13_gram1544_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0xa25164a95198a941215095a891a851a850a891a4718387a1a081a941a031 box17503_13_gram1544_run0_eq (box17503_13_gram1544_run8_eq)

private def box17503_13_gram1544_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1544_run8 0 0 8 10 (-95024492582796) false).map Grid.toRows)
private def box17503_13_gram1544_left : Option (Grid 11) := box17503_13_gram1544_leftRows.map Grid.ofRows
private theorem box17503_13_gram1544_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1544_run8 0 0 8 10 (-95024492582796) false = box17503_13_gram1544_left := by decide +kernel

private def box17503_13_gram1544_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1544_run8 0 0 8 10 (-95024492582796) true).map Grid.toRows)
private def box17503_13_gram1544_right : Option (Grid 11) := box17503_13_gram1544_rightRows.map Grid.ofRows
private theorem box17503_13_gram1544_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1544_run8 0 0 8 10 (-95024492582796) true = box17503_13_gram1544_right := by decide +kernel

private def box17503_13_gram1545_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1544_left.bind (run row17503Orientation.signs 8 0x312032a821768295a2856194615292a16571a2517251648021306120321032a882956194605275a192a16571a25164a995a85198619475a1a9415031215053a891a861a851a850a886a7718387a184a140a1a381a081))).map Grid.toRows)
private def box17503_13_gram1545_run0 : Option (Grid 11) := box17503_13_gram1545_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1545_run0_eq : (box17503_13_gram1544_left.bind (run row17503Orientation.signs 8 0x312032a821768295a2856194615292a16571a2517251648021306120321032a882956194605275a192a16571a25164a995a85198619475a1a9415031215053a891a861a851a850a886a7718387a184a140a1a381a081)) = box17503_13_gram1545_run0 := by decide +kernel

private def box17503_13_gram1545_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1545_run0.bind (run row17503Orientation.signs 8 0x312032a821768295a2856194615292a16571a2517251648021306120321032a882956194605275a192a16571a25164a995a85198619475a1a9415031215053a891a861a851a8))).map Grid.toRows)
private def box17503_13_gram1545_run8 : Option (Grid 11) := box17503_13_gram1545_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1545_run8_eq : (box17503_13_gram1545_run0.bind (run row17503Orientation.signs 8 0x312032a821768295a2856194615292a16571a2517251648021306120321032a882956194605275a192a16571a25164a995a85198619475a1a9415031215053a891a861a851a8)) = box17503_13_gram1545_run8 := by decide +kernel

private def box17503_13_gram1545_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1545_run8.bind (run row17503Orientation.signs 8 0x312032a821768295a2856194615292a16571a2517251648021306120321032a882956194605275a192a16571a25164a995a851986194))).map Grid.toRows)
private def box17503_13_gram1545_run16 : Option (Grid 11) := box17503_13_gram1545_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1545_run16_eq : (box17503_13_gram1545_run8.bind (run row17503Orientation.signs 8 0x312032a821768295a2856194615292a16571a2517251648021306120321032a882956194605275a192a16571a25164a995a851986194)) = box17503_13_gram1545_run16 := by decide +kernel

private def box17503_13_gram1545_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1545_run16.bind (run row17503Orientation.signs 8 0x312032a821768295a2856194615292a16571a2517251648021306120321032a8829561946052))).map Grid.toRows)
private def box17503_13_gram1545_run24 : Option (Grid 11) := box17503_13_gram1545_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1545_run24_eq : (box17503_13_gram1545_run16.bind (run row17503Orientation.signs 8 0x312032a821768295a2856194615292a16571a2517251648021306120321032a8829561946052)) = box17503_13_gram1545_run24 := by decide +kernel

private def box17503_13_gram1545_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1545_run24.bind (run row17503Orientation.signs 8 0x312032a821768295a2856194615292a16571a2517251))).map Grid.toRows)
private def box17503_13_gram1545_run32 : Option (Grid 11) := box17503_13_gram1545_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1545_run32_eq : (box17503_13_gram1545_run24.bind (run row17503Orientation.signs 8 0x312032a821768295a2856194615292a16571a2517251)) = box17503_13_gram1545_run32 := by decide +kernel

private def box17503_13_gram1545_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1545_run32.bind (run row17503Orientation.signs 3 0x312032a82176))).map Grid.toRows)
private def box17503_13_gram1545_run40 : Option (Grid 11) := box17503_13_gram1545_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1545_run40_eq : (box17503_13_gram1545_run32.bind (run row17503Orientation.signs 3 0x312032a82176)) = box17503_13_gram1545_run40 := by decide +kernel

private theorem box17503_13_gram1545_run : box17503_13_gram1544_left.bind (run row17503Orientation.signs 43 0x312032a821768295a2856194615292a16571a2517251648021306120321032a882956194605275a192a16571a25164a995a85198619475a1a9415031215053a891a861a851a850a886a7718387a184a140a1a381a081) = box17503_13_gram1545_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0x312032a821768295a2856194615292a16571a2517251648021306120321032a882956194605275a192a16571a25164a995a85198619475a1a9415031215053a891a861a851a850a886a7718387a184a140a1a381a081 box17503_13_gram1545_run0_eq (run_from_eq row17503Orientation.signs 8 27 0x312032a821768295a2856194615292a16571a2517251648021306120321032a882956194605275a192a16571a25164a995a85198619475a1a9415031215053a891a861a851a8 box17503_13_gram1545_run8_eq (run_from_eq row17503Orientation.signs 8 19 0x312032a821768295a2856194615292a16571a2517251648021306120321032a882956194605275a192a16571a25164a995a851986194 box17503_13_gram1545_run16_eq (run_from_eq row17503Orientation.signs 8 11 0x312032a821768295a2856194615292a16571a2517251648021306120321032a8829561946052 box17503_13_gram1545_run24_eq (run_from_eq row17503Orientation.signs 8 3 0x312032a821768295a2856194615292a16571a2517251 box17503_13_gram1545_run32_eq (box17503_13_gram1545_run40_eq)))))

def box17503_13_gram1545 : Tree 11 := .close 43 0x312032a821768295a2856194615292a16571a2517251648021306120321032a882956194605275a192a16571a25164a995a85198619475a1a9415031215053a891a861a851a850a886a7718387a184a140a1a381a081
private theorem box17503_13_gram1545_checked : box17503_13_gram1545.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1544_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1545_run (by decide +kernel)

private def box17503_13_gram1546_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1544_right.bind (run row17503Orientation.signs 8 0x321032a8217661946453659263729172976292a17261a251725121306120321032a882a58295a285718360526571a25121306120321095a832a887a582a5829561945043605275a154a192a14381a251a94121a095a853a891a851a850a884a140a1a381a081))).map Grid.toRows)
private def box17503_13_gram1546_run0 : Option (Grid 11) := box17503_13_gram1546_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1546_run0_eq : (box17503_13_gram1544_right.bind (run row17503Orientation.signs 8 0x321032a8217661946453659263729172976292a17261a251725121306120321032a882a58295a285718360526571a25121306120321095a832a887a582a5829561945043605275a154a192a14381a251a94121a095a853a891a851a850a884a140a1a381a081)) = box17503_13_gram1546_run0 := by decide +kernel

private def box17503_13_gram1546_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1546_run0.bind (run row17503Orientation.signs 8 0x321032a8217661946453659263729172976292a17261a251725121306120321032a882a58295a285718360526571a25121306120321095a832a887a582a5829561945043605275a154a192a14381a251a94121a095a8))).map Grid.toRows)
private def box17503_13_gram1546_run8 : Option (Grid 11) := box17503_13_gram1546_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1546_run8_eq : (box17503_13_gram1546_run0.bind (run row17503Orientation.signs 8 0x321032a8217661946453659263729172976292a17261a251725121306120321032a882a58295a285718360526571a25121306120321095a832a887a582a5829561945043605275a154a192a14381a251a94121a095a8)) = box17503_13_gram1546_run8 := by decide +kernel

private def box17503_13_gram1546_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1546_run8.bind (run row17503Orientation.signs 8 0x321032a8217661946453659263729172976292a17261a251725121306120321032a882a58295a285718360526571a25121306120321095a832a887a582a58295619450436052))).map Grid.toRows)
private def box17503_13_gram1546_run16 : Option (Grid 11) := box17503_13_gram1546_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1546_run16_eq : (box17503_13_gram1546_run8.bind (run row17503Orientation.signs 8 0x321032a8217661946453659263729172976292a17261a251725121306120321032a882a58295a285718360526571a25121306120321095a832a887a582a58295619450436052)) = box17503_13_gram1546_run16 := by decide +kernel

private def box17503_13_gram1546_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1546_run16.bind (run row17503Orientation.signs 8 0x321032a8217661946453659263729172976292a17261a251725121306120321032a882a58295a285718360526571a251213061203210))).map Grid.toRows)
private def box17503_13_gram1546_run24 : Option (Grid 11) := box17503_13_gram1546_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1546_run24_eq : (box17503_13_gram1546_run16.bind (run row17503Orientation.signs 8 0x321032a8217661946453659263729172976292a17261a251725121306120321032a882a58295a285718360526571a251213061203210)) = box17503_13_gram1546_run24 := by decide +kernel

private def box17503_13_gram1546_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1546_run24.bind (run row17503Orientation.signs 8 0x321032a8217661946453659263729172976292a17261a251725121306120321032a882a58295))).map Grid.toRows)
private def box17503_13_gram1546_run32 : Option (Grid 11) := box17503_13_gram1546_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1546_run32_eq : (box17503_13_gram1546_run24.bind (run row17503Orientation.signs 8 0x321032a8217661946453659263729172976292a17261a251725121306120321032a882a58295)) = box17503_13_gram1546_run32 := by decide +kernel

private def box17503_13_gram1546_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1546_run32.bind (run row17503Orientation.signs 8 0x321032a8217661946453659263729172976292a17261))).map Grid.toRows)
private def box17503_13_gram1546_run40 : Option (Grid 11) := box17503_13_gram1546_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1546_run40_eq : (box17503_13_gram1546_run32.bind (run row17503Orientation.signs 8 0x321032a8217661946453659263729172976292a17261)) = box17503_13_gram1546_run40 := by decide +kernel

private def box17503_13_gram1546_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1546_run40.bind (run row17503Orientation.signs 3 0x321032a82176))).map Grid.toRows)
private def box17503_13_gram1546_run48 : Option (Grid 11) := box17503_13_gram1546_run48Rows.map Grid.ofRows
private theorem box17503_13_gram1546_run48_eq : (box17503_13_gram1546_run40.bind (run row17503Orientation.signs 3 0x321032a82176)) = box17503_13_gram1546_run48 := by decide +kernel

private theorem box17503_13_gram1546_run : box17503_13_gram1544_right.bind (run row17503Orientation.signs 51 0x321032a8217661946453659263729172976292a17261a251725121306120321032a882a58295a285718360526571a25121306120321095a832a887a582a5829561945043605275a154a192a14381a251a94121a095a853a891a851a850a884a140a1a381a081) = box17503_13_gram1546_run48 :=
  run_from_eq row17503Orientation.signs 8 43 0x321032a8217661946453659263729172976292a17261a251725121306120321032a882a58295a285718360526571a25121306120321095a832a887a582a5829561945043605275a154a192a14381a251a94121a095a853a891a851a850a884a140a1a381a081 box17503_13_gram1546_run0_eq (run_from_eq row17503Orientation.signs 8 35 0x321032a8217661946453659263729172976292a17261a251725121306120321032a882a58295a285718360526571a25121306120321095a832a887a582a5829561945043605275a154a192a14381a251a94121a095a8 box17503_13_gram1546_run8_eq (run_from_eq row17503Orientation.signs 8 27 0x321032a8217661946453659263729172976292a17261a251725121306120321032a882a58295a285718360526571a25121306120321095a832a887a582a58295619450436052 box17503_13_gram1546_run16_eq (run_from_eq row17503Orientation.signs 8 19 0x321032a8217661946453659263729172976292a17261a251725121306120321032a882a58295a285718360526571a251213061203210 box17503_13_gram1546_run24_eq (run_from_eq row17503Orientation.signs 8 11 0x321032a8217661946453659263729172976292a17261a251725121306120321032a882a58295 box17503_13_gram1546_run32_eq (run_from_eq row17503Orientation.signs 8 3 0x321032a8217661946453659263729172976292a17261 box17503_13_gram1546_run40_eq (box17503_13_gram1546_run48_eq))))))

def box17503_13_gram1546 : Tree 11 := .close 51 0x321032a8217661946453659263729172976292a17261a251725121306120321032a882a58295a285718360526571a25121306120321095a832a887a582a5829561945043605275a154a192a14381a251a94121a095a853a891a851a850a884a140a1a381a081
private theorem box17503_13_gram1546_checked : box17503_13_gram1546.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1544_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1546_run (by decide +kernel)

def box17503_13_gram1544 : Tree 11 := .split 15 0xa25164a95198a941215095a891a851a850a891a4718387a1a081a941a031 8 10 (-95024492582796) box17503_13_gram1545 box17503_13_gram1546
private theorem box17503_13_gram1544_checked : box17503_13_gram1544.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1540_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1544_run box17503_13_gram1544_left_eq box17503_13_gram1544_right_eq box17503_13_gram1545_checked box17503_13_gram1546_checked

def box17503_13_gram1540 : Tree 11 := .split 12 0x954354a1938153a891a851a850a1a3814381a08184318031 1 10 (132157911031555) box17503_13_gram1541 box17503_13_gram1544
private theorem box17503_13_gram1540_checked : box17503_13_gram1540.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1534_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1540_run box17503_13_gram1540_left_eq box17503_13_gram1540_right_eq box17503_13_gram1541_checked box17503_13_gram1544_checked

def box17503_13_gram1534 : Tree 11 := .split 4 0x90319381a94191a8 1 8 (164169362333132) box17503_13_gram1535 box17503_13_gram1540
private theorem box17503_13_gram1534_checked : box17503_13_gram1534.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1533_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1534_run box17503_13_gram1534_left_eq box17503_13_gram1534_right_eq box17503_13_gram1535_checked box17503_13_gram1540_checked

private def box17503_13_gram1547_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1533_right.bind (run row17503Orientation.signs 3 0x9031938191a8))).map Grid.toRows)
private def box17503_13_gram1547_run0 : Option (Grid 11) := box17503_13_gram1547_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1547_run0_eq : (box17503_13_gram1533_right.bind (run row17503Orientation.signs 3 0x9031938191a8)) = box17503_13_gram1547_run0 := by decide +kernel

private theorem box17503_13_gram1547_run : box17503_13_gram1533_right.bind (run row17503Orientation.signs 3 0x9031938191a8) = box17503_13_gram1547_run0 :=
  box17503_13_gram1547_run0_eq

private def box17503_13_gram1547_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1547_run0 0 0 1 8 (164169362333132) false).map Grid.toRows)
private def box17503_13_gram1547_left : Option (Grid 11) := box17503_13_gram1547_leftRows.map Grid.ofRows
private theorem box17503_13_gram1547_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1547_run0 0 0 1 8 (164169362333132) false = box17503_13_gram1547_left := by decide +kernel

private def box17503_13_gram1547_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1547_run0 0 0 1 8 (164169362333132) true).map Grid.toRows)
private def box17503_13_gram1547_right : Option (Grid 11) := box17503_13_gram1547_rightRows.map Grid.ofRows
private theorem box17503_13_gram1547_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1547_run0 0 0 1 8 (164169362333132) true = box17503_13_gram1547_right := by decide +kernel

private def box17503_13_gram1548_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1547_left.bind (run row17503Orientation.signs 8 0xa94393a8a94393a8a94321a093a8a285a94382a093a8a28582a0a943954354a193814381a251a94153a851a850a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_13_gram1548_run0 : Option (Grid 11) := box17503_13_gram1548_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1548_run0_eq : (box17503_13_gram1547_left.bind (run row17503Orientation.signs 8 0xa94393a8a94393a8a94321a093a8a285a94382a093a8a28582a0a943954354a193814381a251a94153a851a850a8918484a1a381a0818031)) = box17503_13_gram1548_run0 := by decide +kernel

private def box17503_13_gram1548_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1548_run0.bind (run row17503Orientation.signs 8 0xa94393a8a94393a8a94321a093a8a285a94382a093a8a28582a0a943954354a193814381a251a941))).map Grid.toRows)
private def box17503_13_gram1548_run8 : Option (Grid 11) := box17503_13_gram1548_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1548_run8_eq : (box17503_13_gram1548_run0.bind (run row17503Orientation.signs 8 0xa94393a8a94393a8a94321a093a8a285a94382a093a8a28582a0a943954354a193814381a251a941)) = box17503_13_gram1548_run8 := by decide +kernel

private def box17503_13_gram1548_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1548_run8.bind (run row17503Orientation.signs 8 0xa94393a8a94393a8a94321a093a8a285a94382a093a8a285))).map Grid.toRows)
private def box17503_13_gram1548_run16 : Option (Grid 11) := box17503_13_gram1548_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1548_run16_eq : (box17503_13_gram1548_run8.bind (run row17503Orientation.signs 8 0xa94393a8a94393a8a94321a093a8a285a94382a093a8a285)) = box17503_13_gram1548_run16 := by decide +kernel

private def box17503_13_gram1548_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1548_run16.bind (run row17503Orientation.signs 4 0xa94393a8a94393a8))).map Grid.toRows)
private def box17503_13_gram1548_run24 : Option (Grid 11) := box17503_13_gram1548_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1548_run24_eq : (box17503_13_gram1548_run16.bind (run row17503Orientation.signs 4 0xa94393a8a94393a8)) = box17503_13_gram1548_run24 := by decide +kernel

private theorem box17503_13_gram1548_run : box17503_13_gram1547_left.bind (run row17503Orientation.signs 28 0xa94393a8a94393a8a94321a093a8a285a94382a093a8a28582a0a943954354a193814381a251a94153a851a850a8918484a1a381a0818031) = box17503_13_gram1548_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0xa94393a8a94393a8a94321a093a8a285a94382a093a8a28582a0a943954354a193814381a251a94153a851a850a8918484a1a381a0818031 box17503_13_gram1548_run0_eq (run_from_eq row17503Orientation.signs 8 12 0xa94393a8a94393a8a94321a093a8a285a94382a093a8a28582a0a943954354a193814381a251a941 box17503_13_gram1548_run8_eq (run_from_eq row17503Orientation.signs 8 4 0xa94393a8a94393a8a94321a093a8a285a94382a093a8a285 box17503_13_gram1548_run16_eq (box17503_13_gram1548_run24_eq)))

private def box17503_13_gram1548_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1548_run24 0 0 1 10 (132157911031555) false).map Grid.toRows)
private def box17503_13_gram1548_left : Option (Grid 11) := box17503_13_gram1548_leftRows.map Grid.ofRows
private theorem box17503_13_gram1548_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1548_run24 0 0 1 10 (132157911031555) false = box17503_13_gram1548_left := by decide +kernel

private def box17503_13_gram1548_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1548_run24 0 0 1 10 (132157911031555) true).map Grid.toRows)
private def box17503_13_gram1548_right : Option (Grid 11) := box17503_13_gram1548_rightRows.map Grid.ofRows
private theorem box17503_13_gram1548_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1548_run24 0 0 1 10 (132157911031555) true = box17503_13_gram1548_right := by decide +kernel

private def box17503_13_gram1549_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1548_left.bind (run row17503Orientation.signs 8 0x809490a292a1a94191809184908491a2905284a192a140a1a081))).map Grid.toRows)
private def box17503_13_gram1549_run0 : Option (Grid 11) := box17503_13_gram1549_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1549_run0_eq : (box17503_13_gram1548_left.bind (run row17503Orientation.signs 8 0x809490a292a1a94191809184908491a2905284a192a140a1a081)) = box17503_13_gram1549_run0 := by decide +kernel

private def box17503_13_gram1549_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1549_run0.bind (run row17503Orientation.signs 5 0x809490a292a1a9419180))).map Grid.toRows)
private def box17503_13_gram1549_run8 : Option (Grid 11) := box17503_13_gram1549_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1549_run8_eq : (box17503_13_gram1549_run0.bind (run row17503Orientation.signs 5 0x809490a292a1a9419180)) = box17503_13_gram1549_run8 := by decide +kernel

private theorem box17503_13_gram1549_run : box17503_13_gram1548_left.bind (run row17503Orientation.signs 13 0x809490a292a1a94191809184908491a2905284a192a140a1a081) = box17503_13_gram1549_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x809490a292a1a94191809184908491a2905284a192a140a1a081 box17503_13_gram1549_run0_eq (box17503_13_gram1549_run8_eq)

def box17503_13_gram1549 : Tree 11 := .close 13 0x809490a292a1a94191809184908491a2905284a192a140a1a081
private theorem box17503_13_gram1549_checked : box17503_13_gram1549.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1548_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1549_run (by decide +kernel)

private def box17503_13_gram1550_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1548_right.bind (run row17503Orientation.signs 8 0x809490a2905292a1a941918091a891849084905284a192a140a1a081))).map Grid.toRows)
private def box17503_13_gram1550_run0 : Option (Grid 11) := box17503_13_gram1550_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1550_run0_eq : (box17503_13_gram1548_right.bind (run row17503Orientation.signs 8 0x809490a2905292a1a941918091a891849084905284a192a140a1a081)) = box17503_13_gram1550_run0 := by decide +kernel

private def box17503_13_gram1550_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1550_run0.bind (run row17503Orientation.signs 6 0x809490a2905292a1a9419180))).map Grid.toRows)
private def box17503_13_gram1550_run8 : Option (Grid 11) := box17503_13_gram1550_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1550_run8_eq : (box17503_13_gram1550_run0.bind (run row17503Orientation.signs 6 0x809490a2905292a1a9419180)) = box17503_13_gram1550_run8 := by decide +kernel

private theorem box17503_13_gram1550_run : box17503_13_gram1548_right.bind (run row17503Orientation.signs 14 0x809490a2905292a1a941918091a891849084905284a192a140a1a081) = box17503_13_gram1550_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x809490a2905292a1a941918091a891849084905284a192a140a1a081 box17503_13_gram1550_run0_eq (box17503_13_gram1550_run8_eq)

def box17503_13_gram1550 : Tree 11 := .close 14 0x809490a2905292a1a941918091a891849084905284a192a140a1a081
private theorem box17503_13_gram1550_checked : box17503_13_gram1550.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1548_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1550_run (by decide +kernel)

def box17503_13_gram1548 : Tree 11 := .split 28 0xa94393a8a94393a8a94321a093a8a285a94382a093a8a28582a0a943954354a193814381a251a94153a851a850a8918484a1a381a0818031 1 10 (132157911031555) box17503_13_gram1549 box17503_13_gram1550
private theorem box17503_13_gram1548_checked : box17503_13_gram1548.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1547_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1548_run box17503_13_gram1548_left_eq box17503_13_gram1548_right_eq box17503_13_gram1549_checked box17503_13_gram1550_checked

private def box17503_13_gram1551_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1547_right.bind (run row17503Orientation.signs 8 0x954354a153a851a8a981a3819381438184318031))).map Grid.toRows)
private def box17503_13_gram1551_run0 : Option (Grid 11) := box17503_13_gram1551_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1551_run0_eq : (box17503_13_gram1547_right.bind (run row17503Orientation.signs 8 0x954354a153a851a8a981a3819381438184318031)) = box17503_13_gram1551_run0 := by decide +kernel

private def box17503_13_gram1551_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1551_run0.bind (run row17503Orientation.signs 2 0x954354a1))).map Grid.toRows)
private def box17503_13_gram1551_run8 : Option (Grid 11) := box17503_13_gram1551_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1551_run8_eq : (box17503_13_gram1551_run0.bind (run row17503Orientation.signs 2 0x954354a1)) = box17503_13_gram1551_run8 := by decide +kernel

private theorem box17503_13_gram1551_run : box17503_13_gram1547_right.bind (run row17503Orientation.signs 10 0x954354a153a851a8a981a3819381438184318031) = box17503_13_gram1551_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x954354a153a851a8a981a3819381438184318031 box17503_13_gram1551_run0_eq (box17503_13_gram1551_run8_eq)

private def box17503_13_gram1551_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1551_run8 0 0 1 10 (132157911031555) false).map Grid.toRows)
private def box17503_13_gram1551_left : Option (Grid 11) := box17503_13_gram1551_leftRows.map Grid.ofRows
private theorem box17503_13_gram1551_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1551_run8 0 0 1 10 (132157911031555) false = box17503_13_gram1551_left := by decide +kernel

private def box17503_13_gram1551_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1551_run8 0 0 1 10 (132157911031555) true).map Grid.toRows)
private def box17503_13_gram1551_right : Option (Grid 11) := box17503_13_gram1551_rightRows.map Grid.ofRows
private theorem box17503_13_gram1551_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1551_run8 0 0 1 10 (132157911031555) true = box17503_13_gram1551_right := by decide +kernel

private def box17503_13_gram1552_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1551_left.bind (run row17503Orientation.signs 8 0x729692a193a8a285a94382a021a093a8a285a943438182a084a1a381a081a251))).map Grid.toRows)
private def box17503_13_gram1552_run0 : Option (Grid 11) := box17503_13_gram1552_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1552_run0_eq : (box17503_13_gram1551_left.bind (run row17503Orientation.signs 8 0x729692a193a8a285a94382a021a093a8a285a943438182a084a1a381a081a251)) = box17503_13_gram1552_run0 := by decide +kernel

private def box17503_13_gram1552_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1552_run0.bind (run row17503Orientation.signs 8 0x729692a193a8a285a94382a021a093a8))).map Grid.toRows)
private def box17503_13_gram1552_run8 : Option (Grid 11) := box17503_13_gram1552_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1552_run8_eq : (box17503_13_gram1552_run0.bind (run row17503Orientation.signs 8 0x729692a193a8a285a94382a021a093a8)) = box17503_13_gram1552_run8 := by decide +kernel

private theorem box17503_13_gram1552_run : box17503_13_gram1551_left.bind (run row17503Orientation.signs 16 0x729692a193a8a285a94382a021a093a8a285a943438182a084a1a381a081a251) = box17503_13_gram1552_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x729692a193a8a285a94382a021a093a8a285a943438182a084a1a381a081a251 box17503_13_gram1552_run0_eq (box17503_13_gram1552_run8_eq)

private def box17503_13_gram1552_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1552_run8 0 0 8 10 (-82646686433209) false).map Grid.toRows)
private def box17503_13_gram1552_left : Option (Grid 11) := box17503_13_gram1552_leftRows.map Grid.ofRows
private theorem box17503_13_gram1552_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1552_run8 0 0 8 10 (-82646686433209) false = box17503_13_gram1552_left := by decide +kernel

private def box17503_13_gram1552_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1552_run8 0 0 8 10 (-82646686433209) true).map Grid.toRows)
private def box17503_13_gram1552_right : Option (Grid 11) := box17503_13_gram1552_rightRows.map Grid.ofRows
private theorem box17503_13_gram1552_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1552_run8 0 0 8 10 (-82646686433209) true = box17503_13_gram1552_right := by decide +kernel

private def box17503_13_gram1553_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1552_left.bind (run row17503Orientation.signs 8 0x3210217632946194918464536592637292a14381a25172518490428091802180321082a932a8729682959762905275a192a1a25172514251a941502121a09180612097a895a893a87183a9439052605275a154a192a14381a251502121a095a893a853a891a851a850a8a2859184908487a3a94387a184a140a1a381a081))).map Grid.toRows)
private def box17503_13_gram1553_run0 : Option (Grid 11) := box17503_13_gram1553_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1553_run0_eq : (box17503_13_gram1552_left.bind (run row17503Orientation.signs 8 0x3210217632946194918464536592637292a14381a25172518490428091802180321082a932a8729682959762905275a192a1a25172514251a941502121a09180612097a895a893a87183a9439052605275a154a192a14381a251502121a095a893a853a891a851a850a8a2859184908487a3a94387a184a140a1a381a081)) = box17503_13_gram1553_run0 := by decide +kernel

private def box17503_13_gram1553_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1553_run0.bind (run row17503Orientation.signs 8 0x3210217632946194918464536592637292a14381a25172518490428091802180321082a932a8729682959762905275a192a1a25172514251a941502121a09180612097a895a893a87183a9439052605275a154a192a14381a251502121a095a893a853a891a851a850a8a2859184))).map Grid.toRows)
private def box17503_13_gram1553_run8 : Option (Grid 11) := box17503_13_gram1553_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1553_run8_eq : (box17503_13_gram1553_run0.bind (run row17503Orientation.signs 8 0x3210217632946194918464536592637292a14381a25172518490428091802180321082a932a8729682959762905275a192a1a25172514251a941502121a09180612097a895a893a87183a9439052605275a154a192a14381a251502121a095a893a853a891a851a850a8a2859184)) = box17503_13_gram1553_run8 := by decide +kernel

private def box17503_13_gram1553_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1553_run8.bind (run row17503Orientation.signs 8 0x3210217632946194918464536592637292a14381a25172518490428091802180321082a932a8729682959762905275a192a1a25172514251a941502121a09180612097a895a893a87183a9439052605275a154a192a14381a251502121a0))).map Grid.toRows)
private def box17503_13_gram1553_run16 : Option (Grid 11) := box17503_13_gram1553_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1553_run16_eq : (box17503_13_gram1553_run8.bind (run row17503Orientation.signs 8 0x3210217632946194918464536592637292a14381a25172518490428091802180321082a932a8729682959762905275a192a1a25172514251a941502121a09180612097a895a893a87183a9439052605275a154a192a14381a251502121a0)) = box17503_13_gram1553_run16 := by decide +kernel

private def box17503_13_gram1553_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1553_run16.bind (run row17503Orientation.signs 8 0x3210217632946194918464536592637292a14381a25172518490428091802180321082a932a8729682959762905275a192a1a25172514251a941502121a09180612097a895a893a87183a9439052))).map Grid.toRows)
private def box17503_13_gram1553_run24 : Option (Grid 11) := box17503_13_gram1553_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1553_run24_eq : (box17503_13_gram1553_run16.bind (run row17503Orientation.signs 8 0x3210217632946194918464536592637292a14381a25172518490428091802180321082a932a8729682959762905275a192a1a25172514251a941502121a09180612097a895a893a87183a9439052)) = box17503_13_gram1553_run24 := by decide +kernel

private def box17503_13_gram1553_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1553_run24.bind (run row17503Orientation.signs 8 0x3210217632946194918464536592637292a14381a25172518490428091802180321082a932a8729682959762905275a192a1a25172514251a941502121a0))).map Grid.toRows)
private def box17503_13_gram1553_run32 : Option (Grid 11) := box17503_13_gram1553_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1553_run32_eq : (box17503_13_gram1553_run24.bind (run row17503Orientation.signs 8 0x3210217632946194918464536592637292a14381a25172518490428091802180321082a932a8729682959762905275a192a1a25172514251a941502121a0)) = box17503_13_gram1553_run32 := by decide +kernel

private def box17503_13_gram1553_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1553_run32.bind (run row17503Orientation.signs 8 0x3210217632946194918464536592637292a14381a25172518490428091802180321082a932a87296829597629052))).map Grid.toRows)
private def box17503_13_gram1553_run40 : Option (Grid 11) := box17503_13_gram1553_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1553_run40_eq : (box17503_13_gram1553_run32.bind (run row17503Orientation.signs 8 0x3210217632946194918464536592637292a14381a25172518490428091802180321082a932a87296829597629052)) = box17503_13_gram1553_run40 := by decide +kernel

private def box17503_13_gram1553_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1553_run40.bind (run row17503Orientation.signs 8 0x3210217632946194918464536592637292a14381a2517251849042809180))).map Grid.toRows)
private def box17503_13_gram1553_run48 : Option (Grid 11) := box17503_13_gram1553_run48Rows.map Grid.ofRows
private theorem box17503_13_gram1553_run48_eq : (box17503_13_gram1553_run40.bind (run row17503Orientation.signs 8 0x3210217632946194918464536592637292a14381a2517251849042809180)) = box17503_13_gram1553_run48 := by decide +kernel

private def box17503_13_gram1553_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1553_run48.bind (run row17503Orientation.signs 7 0x3210217632946194918464536592))).map Grid.toRows)
private def box17503_13_gram1553_run56 : Option (Grid 11) := box17503_13_gram1553_run56Rows.map Grid.ofRows
private theorem box17503_13_gram1553_run56_eq : (box17503_13_gram1553_run48.bind (run row17503Orientation.signs 7 0x3210217632946194918464536592)) = box17503_13_gram1553_run56 := by decide +kernel

private theorem box17503_13_gram1553_run : box17503_13_gram1552_left.bind (run row17503Orientation.signs 63 0x3210217632946194918464536592637292a14381a25172518490428091802180321082a932a8729682959762905275a192a1a25172514251a941502121a09180612097a895a893a87183a9439052605275a154a192a14381a251502121a095a893a853a891a851a850a8a2859184908487a3a94387a184a140a1a381a081) = box17503_13_gram1553_run56 :=
  run_from_eq row17503Orientation.signs 8 55 0x3210217632946194918464536592637292a14381a25172518490428091802180321082a932a8729682959762905275a192a1a25172514251a941502121a09180612097a895a893a87183a9439052605275a154a192a14381a251502121a095a893a853a891a851a850a8a2859184908487a3a94387a184a140a1a381a081 box17503_13_gram1553_run0_eq (run_from_eq row17503Orientation.signs 8 47 0x3210217632946194918464536592637292a14381a25172518490428091802180321082a932a8729682959762905275a192a1a25172514251a941502121a09180612097a895a893a87183a9439052605275a154a192a14381a251502121a095a893a853a891a851a850a8a2859184 box17503_13_gram1553_run8_eq (run_from_eq row17503Orientation.signs 8 39 0x3210217632946194918464536592637292a14381a25172518490428091802180321082a932a8729682959762905275a192a1a25172514251a941502121a09180612097a895a893a87183a9439052605275a154a192a14381a251502121a0 box17503_13_gram1553_run16_eq (run_from_eq row17503Orientation.signs 8 31 0x3210217632946194918464536592637292a14381a25172518490428091802180321082a932a8729682959762905275a192a1a25172514251a941502121a09180612097a895a893a87183a9439052 box17503_13_gram1553_run24_eq (run_from_eq row17503Orientation.signs 8 23 0x3210217632946194918464536592637292a14381a25172518490428091802180321082a932a8729682959762905275a192a1a25172514251a941502121a0 box17503_13_gram1553_run32_eq (run_from_eq row17503Orientation.signs 8 15 0x3210217632946194918464536592637292a14381a25172518490428091802180321082a932a87296829597629052 box17503_13_gram1553_run40_eq (run_from_eq row17503Orientation.signs 8 7 0x3210217632946194918464536592637292a14381a2517251849042809180 box17503_13_gram1553_run48_eq (box17503_13_gram1553_run56_eq)))))))

def box17503_13_gram1553 : Tree 11 := .close 63 0x3210217632946194918464536592637292a14381a25172518490428091802180321082a932a8729682959762905275a192a1a25172514251a941502121a09180612097a895a893a87183a9439052605275a154a192a14381a251502121a095a893a853a891a851a850a8a2859184908487a3a94387a184a140a1a381a081
private theorem box17503_13_gram1553_checked : box17503_13_gram1553.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1552_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1553_run (by decide +kernel)

private def box17503_13_gram1554_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1552_right.bind (run row17503Orientation.signs 8 0x321032a921a993a8a29882a7729692768295a2859285a943976292a14381a251725182a021a097a895a875a893a851a8a285918487a3a94387a184a1a381a08182a0))).map Grid.toRows)
private def box17503_13_gram1554_run0 : Option (Grid 11) := box17503_13_gram1554_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1554_run0_eq : (box17503_13_gram1552_right.bind (run row17503Orientation.signs 8 0x321032a921a993a8a29882a7729692768295a2859285a943976292a14381a251725182a021a097a895a875a893a851a8a285918487a3a94387a184a1a381a08182a0)) = box17503_13_gram1554_run0 := by decide +kernel

private def box17503_13_gram1554_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1554_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a8a29882a7729692768295a2859285a943976292a14381a251725182a021a097a895a875a893a851a8a285))).map Grid.toRows)
private def box17503_13_gram1554_run8 : Option (Grid 11) := box17503_13_gram1554_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1554_run8_eq : (box17503_13_gram1554_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a8a29882a7729692768295a2859285a943976292a14381a251725182a021a097a895a875a893a851a8a285)) = box17503_13_gram1554_run8 := by decide +kernel

private def box17503_13_gram1554_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1554_run8.bind (run row17503Orientation.signs 8 0x321032a921a993a8a29882a7729692768295a2859285a943976292a14381a2517251))).map Grid.toRows)
private def box17503_13_gram1554_run16 : Option (Grid 11) := box17503_13_gram1554_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1554_run16_eq : (box17503_13_gram1554_run8.bind (run row17503Orientation.signs 8 0x321032a921a993a8a29882a7729692768295a2859285a943976292a14381a2517251)) = box17503_13_gram1554_run16 := by decide +kernel

private def box17503_13_gram1554_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1554_run16.bind (run row17503Orientation.signs 8 0x321032a921a993a8a29882a7729692768295))).map Grid.toRows)
private def box17503_13_gram1554_run24 : Option (Grid 11) := box17503_13_gram1554_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1554_run24_eq : (box17503_13_gram1554_run16.bind (run row17503Orientation.signs 8 0x321032a921a993a8a29882a7729692768295)) = box17503_13_gram1554_run24 := by decide +kernel

private def box17503_13_gram1554_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1554_run24.bind (run row17503Orientation.signs 1 0x3210))).map Grid.toRows)
private def box17503_13_gram1554_run32 : Option (Grid 11) := box17503_13_gram1554_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1554_run32_eq : (box17503_13_gram1554_run24.bind (run row17503Orientation.signs 1 0x3210)) = box17503_13_gram1554_run32 := by decide +kernel

private theorem box17503_13_gram1554_run : box17503_13_gram1552_right.bind (run row17503Orientation.signs 33 0x321032a921a993a8a29882a7729692768295a2859285a943976292a14381a251725182a021a097a895a875a893a851a8a285918487a3a94387a184a1a381a08182a0) = box17503_13_gram1554_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x321032a921a993a8a29882a7729692768295a2859285a943976292a14381a251725182a021a097a895a875a893a851a8a285918487a3a94387a184a1a381a08182a0 box17503_13_gram1554_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x321032a921a993a8a29882a7729692768295a2859285a943976292a14381a251725182a021a097a895a875a893a851a8a285 box17503_13_gram1554_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x321032a921a993a8a29882a7729692768295a2859285a943976292a14381a2517251 box17503_13_gram1554_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x321032a921a993a8a29882a7729692768295 box17503_13_gram1554_run24_eq (box17503_13_gram1554_run32_eq))))

def box17503_13_gram1554 : Tree 11 := .close 33 0x321032a921a993a8a29882a7729692768295a2859285a943976292a14381a251725182a021a097a895a875a893a851a8a285918487a3a94387a184a1a381a08182a0
private theorem box17503_13_gram1554_checked : box17503_13_gram1554.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1552_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1554_run (by decide +kernel)

def box17503_13_gram1552 : Tree 11 := .split 16 0x729692a193a8a285a94382a021a093a8a285a943438182a084a1a381a081a251 8 10 (-82646686433209) box17503_13_gram1553 box17503_13_gram1554
private theorem box17503_13_gram1552_checked : box17503_13_gram1552.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1551_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1552_run box17503_13_gram1552_left_eq box17503_13_gram1552_right_eq box17503_13_gram1553_checked box17503_13_gram1554_checked

private def box17503_13_gram1555_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1551_right.bind (run row17503Orientation.signs 8 0x93a8a943a25121a093a8a943a25121a093a8a943a25193a8a943438151a891a484a1a381a081))).map Grid.toRows)
private def box17503_13_gram1555_run0 : Option (Grid 11) := box17503_13_gram1555_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1555_run0_eq : (box17503_13_gram1551_right.bind (run row17503Orientation.signs 8 0x93a8a943a25121a093a8a943a25121a093a8a943a25193a8a943438151a891a484a1a381a081)) = box17503_13_gram1555_run0 := by decide +kernel

private def box17503_13_gram1555_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1555_run0.bind (run row17503Orientation.signs 8 0x93a8a943a25121a093a8a943a25121a093a8a943a251))).map Grid.toRows)
private def box17503_13_gram1555_run8 : Option (Grid 11) := box17503_13_gram1555_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1555_run8_eq : (box17503_13_gram1555_run0.bind (run row17503Orientation.signs 8 0x93a8a943a25121a093a8a943a25121a093a8a943a251)) = box17503_13_gram1555_run8 := by decide +kernel

private def box17503_13_gram1555_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1555_run8.bind (run row17503Orientation.signs 3 0x93a8a943a251))).map Grid.toRows)
private def box17503_13_gram1555_run16 : Option (Grid 11) := box17503_13_gram1555_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1555_run16_eq : (box17503_13_gram1555_run8.bind (run row17503Orientation.signs 3 0x93a8a943a251)) = box17503_13_gram1555_run16 := by decide +kernel

private theorem box17503_13_gram1555_run : box17503_13_gram1551_right.bind (run row17503Orientation.signs 19 0x93a8a943a25121a093a8a943a25121a093a8a943a25193a8a943438151a891a484a1a381a081) = box17503_13_gram1555_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x93a8a943a25121a093a8a943a25121a093a8a943a25193a8a943438151a891a484a1a381a081 box17503_13_gram1555_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x93a8a943a25121a093a8a943a25121a093a8a943a251 box17503_13_gram1555_run8_eq (box17503_13_gram1555_run16_eq))

private def box17503_13_gram1555_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1555_run16 0 0 8 10 (-82646686433209) false).map Grid.toRows)
private def box17503_13_gram1555_left : Option (Grid 11) := box17503_13_gram1555_leftRows.map Grid.ofRows
private theorem box17503_13_gram1555_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1555_run16 0 0 8 10 (-82646686433209) false = box17503_13_gram1555_left := by decide +kernel

private def box17503_13_gram1555_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1555_run16 0 0 8 10 (-82646686433209) true).map Grid.toRows)
private def box17503_13_gram1555_right : Option (Grid 11) := box17503_13_gram1555_rightRows.map Grid.ofRows
private theorem box17503_13_gram1555_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1555_run16 0 0 8 10 (-82646686433209) true = box17503_13_gram1555_right := by decide +kernel

private def box17503_13_gram1556_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1555_left.bind (run row17503Orientation.signs 8 0x2176619491729762615292a1726164517251652121306120321032a882a5829561946592605275a192a1a2512130321064a995a832a882a582957183a94354a192a14381a25121a095a893a891a851a850a8a94387a184a1a381a081))).map Grid.toRows)
private def box17503_13_gram1556_run0 : Option (Grid 11) := box17503_13_gram1556_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1556_run0_eq : (box17503_13_gram1555_left.bind (run row17503Orientation.signs 8 0x2176619491729762615292a1726164517251652121306120321032a882a5829561946592605275a192a1a2512130321064a995a832a882a582957183a94354a192a14381a25121a095a893a891a851a850a8a94387a184a1a381a081)) = box17503_13_gram1556_run0 := by decide +kernel

private def box17503_13_gram1556_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1556_run0.bind (run row17503Orientation.signs 8 0x2176619491729762615292a1726164517251652121306120321032a882a5829561946592605275a192a1a2512130321064a995a832a882a582957183a94354a192a14381a25121a095a893a8))).map Grid.toRows)
private def box17503_13_gram1556_run8 : Option (Grid 11) := box17503_13_gram1556_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1556_run8_eq : (box17503_13_gram1556_run0.bind (run row17503Orientation.signs 8 0x2176619491729762615292a1726164517251652121306120321032a882a5829561946592605275a192a1a2512130321064a995a832a882a582957183a94354a192a14381a25121a095a893a8)) = box17503_13_gram1556_run8 := by decide +kernel

private def box17503_13_gram1556_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1556_run8.bind (run row17503Orientation.signs 8 0x2176619491729762615292a1726164517251652121306120321032a882a5829561946592605275a192a1a2512130321064a995a832a882a582957183))).map Grid.toRows)
private def box17503_13_gram1556_run16 : Option (Grid 11) := box17503_13_gram1556_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1556_run16_eq : (box17503_13_gram1556_run8.bind (run row17503Orientation.signs 8 0x2176619491729762615292a1726164517251652121306120321032a882a5829561946592605275a192a1a2512130321064a995a832a882a582957183)) = box17503_13_gram1556_run16 := by decide +kernel

private def box17503_13_gram1556_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1556_run16.bind (run row17503Orientation.signs 8 0x2176619491729762615292a1726164517251652121306120321032a882a5829561946592605275a192a1a251))).map Grid.toRows)
private def box17503_13_gram1556_run24 : Option (Grid 11) := box17503_13_gram1556_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1556_run24_eq : (box17503_13_gram1556_run16.bind (run row17503Orientation.signs 8 0x2176619491729762615292a1726164517251652121306120321032a882a5829561946592605275a192a1a251)) = box17503_13_gram1556_run24 := by decide +kernel

private def box17503_13_gram1556_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1556_run24.bind (run row17503Orientation.signs 8 0x2176619491729762615292a1726164517251652121306120321032a8))).map Grid.toRows)
private def box17503_13_gram1556_run32 : Option (Grid 11) := box17503_13_gram1556_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1556_run32_eq : (box17503_13_gram1556_run24.bind (run row17503Orientation.signs 8 0x2176619491729762615292a1726164517251652121306120321032a8)) = box17503_13_gram1556_run32 := by decide +kernel

private def box17503_13_gram1556_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1556_run32.bind (run row17503Orientation.signs 6 0x2176619491729762615292a1))).map Grid.toRows)
private def box17503_13_gram1556_run40 : Option (Grid 11) := box17503_13_gram1556_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1556_run40_eq : (box17503_13_gram1556_run32.bind (run row17503Orientation.signs 6 0x2176619491729762615292a1)) = box17503_13_gram1556_run40 := by decide +kernel

private theorem box17503_13_gram1556_run : box17503_13_gram1555_left.bind (run row17503Orientation.signs 46 0x2176619491729762615292a1726164517251652121306120321032a882a5829561946592605275a192a1a2512130321064a995a832a882a582957183a94354a192a14381a25121a095a893a891a851a850a8a94387a184a1a381a081) = box17503_13_gram1556_run40 :=
  run_from_eq row17503Orientation.signs 8 38 0x2176619491729762615292a1726164517251652121306120321032a882a5829561946592605275a192a1a2512130321064a995a832a882a582957183a94354a192a14381a25121a095a893a891a851a850a8a94387a184a1a381a081 box17503_13_gram1556_run0_eq (run_from_eq row17503Orientation.signs 8 30 0x2176619491729762615292a1726164517251652121306120321032a882a5829561946592605275a192a1a2512130321064a995a832a882a582957183a94354a192a14381a25121a095a893a8 box17503_13_gram1556_run8_eq (run_from_eq row17503Orientation.signs 8 22 0x2176619491729762615292a1726164517251652121306120321032a882a5829561946592605275a192a1a2512130321064a995a832a882a582957183 box17503_13_gram1556_run16_eq (run_from_eq row17503Orientation.signs 8 14 0x2176619491729762615292a1726164517251652121306120321032a882a5829561946592605275a192a1a251 box17503_13_gram1556_run24_eq (run_from_eq row17503Orientation.signs 8 6 0x2176619491729762615292a1726164517251652121306120321032a8 box17503_13_gram1556_run32_eq (box17503_13_gram1556_run40_eq)))))

def box17503_13_gram1556 : Tree 11 := .close 46 0x2176619491729762615292a1726164517251652121306120321032a882a5829561946592605275a192a1a2512130321064a995a832a882a582957183a94354a192a14381a25121a095a893a891a851a850a8a94387a184a1a381a081
private theorem box17503_13_gram1556_checked : box17503_13_gram1556.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1555_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1556_run (by decide +kernel)

private def box17503_13_gram1557_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1555_right.bind (run row17503Orientation.signs 8 0x4293428082404230841043104210321082a993a840983294a94390a2905292a1a251425150212130321093a832a842988295a2859285a943504354a1438182a021a095a893a851a8a94384a140a1a381a081a25121a0))).map Grid.toRows)
private def box17503_13_gram1557_run0 : Option (Grid 11) := box17503_13_gram1557_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1557_run0_eq : (box17503_13_gram1555_right.bind (run row17503Orientation.signs 8 0x4293428082404230841043104210321082a993a840983294a94390a2905292a1a251425150212130321093a832a842988295a2859285a943504354a1438182a021a095a893a851a8a94384a140a1a381a081a25121a0)) = box17503_13_gram1557_run0 := by decide +kernel

private def box17503_13_gram1557_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1557_run0.bind (run row17503Orientation.signs 8 0x4293428082404230841043104210321082a993a840983294a94390a2905292a1a251425150212130321093a832a842988295a2859285a943504354a1438182a021a095a893a8))).map Grid.toRows)
private def box17503_13_gram1557_run8 : Option (Grid 11) := box17503_13_gram1557_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1557_run8_eq : (box17503_13_gram1557_run0.bind (run row17503Orientation.signs 8 0x4293428082404230841043104210321082a993a840983294a94390a2905292a1a251425150212130321093a832a842988295a2859285a943504354a1438182a021a095a893a8)) = box17503_13_gram1557_run8 := by decide +kernel

private def box17503_13_gram1557_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1557_run8.bind (run row17503Orientation.signs 8 0x4293428082404230841043104210321082a993a840983294a94390a2905292a1a251425150212130321093a832a842988295a2859285))).map Grid.toRows)
private def box17503_13_gram1557_run16 : Option (Grid 11) := box17503_13_gram1557_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1557_run16_eq : (box17503_13_gram1557_run8.bind (run row17503Orientation.signs 8 0x4293428082404230841043104210321082a993a840983294a94390a2905292a1a251425150212130321093a832a842988295a2859285)) = box17503_13_gram1557_run16 := by decide +kernel

private def box17503_13_gram1557_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1557_run16.bind (run row17503Orientation.signs 8 0x4293428082404230841043104210321082a993a840983294a94390a2905292a1a25142515021))).map Grid.toRows)
private def box17503_13_gram1557_run24 : Option (Grid 11) := box17503_13_gram1557_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1557_run24_eq : (box17503_13_gram1557_run16.bind (run row17503Orientation.signs 8 0x4293428082404230841043104210321082a993a840983294a94390a2905292a1a25142515021)) = box17503_13_gram1557_run24 := by decide +kernel

private def box17503_13_gram1557_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1557_run24.bind (run row17503Orientation.signs 8 0x4293428082404230841043104210321082a993a84098))).map Grid.toRows)
private def box17503_13_gram1557_run32 : Option (Grid 11) := box17503_13_gram1557_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1557_run32_eq : (box17503_13_gram1557_run24.bind (run row17503Orientation.signs 8 0x4293428082404230841043104210321082a993a84098)) = box17503_13_gram1557_run32 := by decide +kernel

private def box17503_13_gram1557_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1557_run32.bind (run row17503Orientation.signs 3 0x429342808240))).map Grid.toRows)
private def box17503_13_gram1557_run40 : Option (Grid 11) := box17503_13_gram1557_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1557_run40_eq : (box17503_13_gram1557_run32.bind (run row17503Orientation.signs 3 0x429342808240)) = box17503_13_gram1557_run40 := by decide +kernel

private theorem box17503_13_gram1557_run : box17503_13_gram1555_right.bind (run row17503Orientation.signs 43 0x4293428082404230841043104210321082a993a840983294a94390a2905292a1a251425150212130321093a832a842988295a2859285a943504354a1438182a021a095a893a851a8a94384a140a1a381a081a25121a0) = box17503_13_gram1557_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0x4293428082404230841043104210321082a993a840983294a94390a2905292a1a251425150212130321093a832a842988295a2859285a943504354a1438182a021a095a893a851a8a94384a140a1a381a081a25121a0 box17503_13_gram1557_run0_eq (run_from_eq row17503Orientation.signs 8 27 0x4293428082404230841043104210321082a993a840983294a94390a2905292a1a251425150212130321093a832a842988295a2859285a943504354a1438182a021a095a893a8 box17503_13_gram1557_run8_eq (run_from_eq row17503Orientation.signs 8 19 0x4293428082404230841043104210321082a993a840983294a94390a2905292a1a251425150212130321093a832a842988295a2859285 box17503_13_gram1557_run16_eq (run_from_eq row17503Orientation.signs 8 11 0x4293428082404230841043104210321082a993a840983294a94390a2905292a1a25142515021 box17503_13_gram1557_run24_eq (run_from_eq row17503Orientation.signs 8 3 0x4293428082404230841043104210321082a993a84098 box17503_13_gram1557_run32_eq (box17503_13_gram1557_run40_eq)))))

def box17503_13_gram1557 : Tree 11 := .close 43 0x4293428082404230841043104210321082a993a840983294a94390a2905292a1a251425150212130321093a832a842988295a2859285a943504354a1438182a021a095a893a851a8a94384a140a1a381a081a25121a0
private theorem box17503_13_gram1557_checked : box17503_13_gram1557.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1555_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1557_run (by decide +kernel)

def box17503_13_gram1555 : Tree 11 := .split 19 0x93a8a943a25121a093a8a943a25121a093a8a943a25193a8a943438151a891a484a1a381a081 8 10 (-82646686433209) box17503_13_gram1556 box17503_13_gram1557
private theorem box17503_13_gram1555_checked : box17503_13_gram1555.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1551_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1555_run box17503_13_gram1555_left_eq box17503_13_gram1555_right_eq box17503_13_gram1556_checked box17503_13_gram1557_checked

def box17503_13_gram1551 : Tree 11 := .split 10 0x954354a153a851a8a981a3819381438184318031 1 10 (132157911031555) box17503_13_gram1552 box17503_13_gram1555
private theorem box17503_13_gram1551_checked : box17503_13_gram1551.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1547_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1551_run box17503_13_gram1551_left_eq box17503_13_gram1551_right_eq box17503_13_gram1552_checked box17503_13_gram1555_checked

def box17503_13_gram1547 : Tree 11 := .split 3 0x9031938191a8 1 8 (164169362333132) box17503_13_gram1548 box17503_13_gram1551
private theorem box17503_13_gram1547_checked : box17503_13_gram1547.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1533_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1547_run box17503_13_gram1547_left_eq box17503_13_gram1547_right_eq box17503_13_gram1548_checked box17503_13_gram1551_checked

def box17503_13_gram1533 : Tree 11 := .split 1 0xa031 8 10 (-88835589508002) box17503_13_gram1534 box17503_13_gram1547
theorem box17503_13_gram1533_checked : box17503_13_gram1533.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1532_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1533_run box17503_13_gram1533_left_eq box17503_13_gram1533_right_eq box17503_13_gram1534_checked box17503_13_gram1547_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
