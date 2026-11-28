module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box06.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box06.Bounds

/-! # Gram checks for row 17503 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_6_gram618_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram617_left.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_6_gram618_run0 : Option (Grid 11) := box17503_6_gram618_run0Rows.map Grid.ofRows
private theorem box17503_6_gram618_run0_eq : (box17503_6_gram617_left.bind (run row17503Orientation.signs 1 0xa285)) = box17503_6_gram618_run0 := by decide +kernel

private theorem box17503_6_gram618_run : box17503_6_gram617_left.bind (run row17503Orientation.signs 1 0xa285) = box17503_6_gram618_run0 :=
  box17503_6_gram618_run0_eq

private def box17503_6_gram618_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram618_run0 0 0 1 8 (172583114980650) false).map Grid.toRows)
private def box17503_6_gram618_left : Option (Grid 11) := box17503_6_gram618_leftRows.map Grid.ofRows
private theorem box17503_6_gram618_left_eq : splitChild? row17503Orientation.signs box17503_6_gram618_run0 0 0 1 8 (172583114980650) false = box17503_6_gram618_left := by decide +kernel

private def box17503_6_gram618_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram618_run0 0 0 1 8 (172583114980650) true).map Grid.toRows)
private def box17503_6_gram618_right : Option (Grid 11) := box17503_6_gram618_rightRows.map Grid.ofRows
private theorem box17503_6_gram618_right_eq : splitChild? row17503Orientation.signs box17503_6_gram618_run0 0 0 1 8 (172583114980650) true = box17503_6_gram618_right := by decide +kernel

private def box17503_6_gram619_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram618_left.bind (run row17503Orientation.signs 4 0x75a851a893818031))).map Grid.toRows)
private def box17503_6_gram619_run0 : Option (Grid 11) := box17503_6_gram619_run0Rows.map Grid.ofRows
private theorem box17503_6_gram619_run0_eq : (box17503_6_gram618_left.bind (run row17503Orientation.signs 4 0x75a851a893818031)) = box17503_6_gram619_run0 := by decide +kernel

private theorem box17503_6_gram619_run : box17503_6_gram618_left.bind (run row17503Orientation.signs 4 0x75a851a893818031) = box17503_6_gram619_run0 :=
  box17503_6_gram619_run0_eq

private def box17503_6_gram619_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram619_run0 0 0 1 10 (108188775249349) false).map Grid.toRows)
private def box17503_6_gram619_left : Option (Grid 11) := box17503_6_gram619_leftRows.map Grid.ofRows
private theorem box17503_6_gram619_left_eq : splitChild? row17503Orientation.signs box17503_6_gram619_run0 0 0 1 10 (108188775249349) false = box17503_6_gram619_left := by decide +kernel

private def box17503_6_gram619_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram619_run0 0 0 1 10 (108188775249349) true).map Grid.toRows)
private def box17503_6_gram619_right : Option (Grid 11) := box17503_6_gram619_rightRows.map Grid.ofRows
private theorem box17503_6_gram619_right_eq : splitChild? row17503Orientation.signs box17503_6_gram619_run0 0 0 1 10 (108188775249349) true = box17503_6_gram619_right := by decide +kernel

private def box17503_6_gram620_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram619_left.bind (run row17503Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box17503_6_gram620_run0 : Option (Grid 11) := box17503_6_gram620_run0Rows.map Grid.ofRows
private theorem box17503_6_gram620_run0_eq : (box17503_6_gram619_left.bind (run row17503Orientation.signs 1 0x75a1)) = box17503_6_gram620_run0 := by decide +kernel

private theorem box17503_6_gram620_run : box17503_6_gram619_left.bind (run row17503Orientation.signs 1 0x75a1) = box17503_6_gram620_run0 :=
  box17503_6_gram620_run0_eq

private def box17503_6_gram620_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram620_run0 0 0 8 10 (-133628207861628) false).map Grid.toRows)
private def box17503_6_gram620_left : Option (Grid 11) := box17503_6_gram620_leftRows.map Grid.ofRows
private theorem box17503_6_gram620_left_eq : splitChild? row17503Orientation.signs box17503_6_gram620_run0 0 0 8 10 (-133628207861628) false = box17503_6_gram620_left := by decide +kernel

private def box17503_6_gram620_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram620_run0 0 0 8 10 (-133628207861628) true).map Grid.toRows)
private def box17503_6_gram620_right : Option (Grid 11) := box17503_6_gram620_rightRows.map Grid.ofRows
private theorem box17503_6_gram620_right_eq : splitChild? row17503Orientation.signs box17503_6_gram620_run0 0 0 8 10 (-133628207861628) true = box17503_6_gram620_right := by decide +kernel

private def box17503_6_gram621_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram620_left.bind (run row17503Orientation.signs 8 0x54a190a1a941903153a891a851a8a28584a1a381a081))).map Grid.toRows)
private def box17503_6_gram621_run0 : Option (Grid 11) := box17503_6_gram621_run0Rows.map Grid.ofRows
private theorem box17503_6_gram621_run0_eq : (box17503_6_gram620_left.bind (run row17503Orientation.signs 8 0x54a190a1a941903153a891a851a8a28584a1a381a081)) = box17503_6_gram621_run0 := by decide +kernel

private def box17503_6_gram621_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram621_run0.bind (run row17503Orientation.signs 3 0x54a190a1a941))).map Grid.toRows)
private def box17503_6_gram621_run8 : Option (Grid 11) := box17503_6_gram621_run8Rows.map Grid.ofRows
private theorem box17503_6_gram621_run8_eq : (box17503_6_gram621_run0.bind (run row17503Orientation.signs 3 0x54a190a1a941)) = box17503_6_gram621_run8 := by decide +kernel

private theorem box17503_6_gram621_run : box17503_6_gram620_left.bind (run row17503Orientation.signs 11 0x54a190a1a941903153a891a851a8a28584a1a381a081) = box17503_6_gram621_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x54a190a1a941903153a891a851a8a28584a1a381a081 box17503_6_gram621_run0_eq (box17503_6_gram621_run8_eq)

private def box17503_6_gram621_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram621_run8 0 0 1 8 (160261277774816) false).map Grid.toRows)
private def box17503_6_gram621_left : Option (Grid 11) := box17503_6_gram621_leftRows.map Grid.ofRows
private theorem box17503_6_gram621_left_eq : splitChild? row17503Orientation.signs box17503_6_gram621_run8 0 0 1 8 (160261277774816) false = box17503_6_gram621_left := by decide +kernel

private def box17503_6_gram621_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram621_run8 0 0 1 8 (160261277774816) true).map Grid.toRows)
private def box17503_6_gram621_right : Option (Grid 11) := box17503_6_gram621_rightRows.map Grid.ofRows
private theorem box17503_6_gram621_right_eq : splitChild? row17503Orientation.signs box17503_6_gram621_run8 0 0 1 8 (160261277774816) true = box17503_6_gram621_right := by decide +kernel

private def box17503_6_gram622_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram621_left.bind (run row17503Orientation.signs 8 0x321021a99276a28532944253824392a1938172514251a94191802130321021a942969276905292a1a251725121a064a79276504397a175a174a1a251725121a053a8718387a175a154a1a381a251a341a041403151a8519871a4954374a154a1438151987483954387a184a193814381a08190818031))).map Grid.toRows)
private def box17503_6_gram622_run0 : Option (Grid 11) := box17503_6_gram622_run0Rows.map Grid.ofRows
private theorem box17503_6_gram622_run0_eq : (box17503_6_gram621_left.bind (run row17503Orientation.signs 8 0x321021a99276a28532944253824392a1938172514251a94191802130321021a942969276905292a1a251725121a064a79276504397a175a174a1a251725121a053a8718387a175a154a1a381a251a341a041403151a8519871a4954374a154a1438151987483954387a184a193814381a08190818031)) = box17503_6_gram622_run0 := by decide +kernel

private def box17503_6_gram622_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram622_run0.bind (run row17503Orientation.signs 8 0x321021a99276a28532944253824392a1938172514251a94191802130321021a942969276905292a1a251725121a064a79276504397a175a174a1a251725121a053a8718387a175a154a1a381a251a341a041403151a8519871a4954374a154a1438151987483))).map Grid.toRows)
private def box17503_6_gram622_run8 : Option (Grid 11) := box17503_6_gram622_run8Rows.map Grid.ofRows
private theorem box17503_6_gram622_run8_eq : (box17503_6_gram622_run0.bind (run row17503Orientation.signs 8 0x321021a99276a28532944253824392a1938172514251a94191802130321021a942969276905292a1a251725121a064a79276504397a175a174a1a251725121a053a8718387a175a154a1a381a251a341a041403151a8519871a4954374a154a1438151987483)) = box17503_6_gram622_run8 := by decide +kernel

private def box17503_6_gram622_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram622_run8.bind (run row17503Orientation.signs 8 0x321021a99276a28532944253824392a1938172514251a94191802130321021a942969276905292a1a251725121a064a79276504397a175a174a1a251725121a053a8718387a175a154a1a381a251a341a041403151a8))).map Grid.toRows)
private def box17503_6_gram622_run16 : Option (Grid 11) := box17503_6_gram622_run16Rows.map Grid.ofRows
private theorem box17503_6_gram622_run16_eq : (box17503_6_gram622_run8.bind (run row17503Orientation.signs 8 0x321021a99276a28532944253824392a1938172514251a94191802130321021a942969276905292a1a251725121a064a79276504397a175a174a1a251725121a053a8718387a175a154a1a381a251a341a041403151a8)) = box17503_6_gram622_run16 := by decide +kernel

private def box17503_6_gram622_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram622_run16.bind (run row17503Orientation.signs 8 0x321021a99276a28532944253824392a1938172514251a94191802130321021a942969276905292a1a251725121a064a79276504397a175a174a1a251725121a053a8718387a1))).map Grid.toRows)
private def box17503_6_gram622_run24 : Option (Grid 11) := box17503_6_gram622_run24Rows.map Grid.ofRows
private theorem box17503_6_gram622_run24_eq : (box17503_6_gram622_run16.bind (run row17503Orientation.signs 8 0x321021a99276a28532944253824392a1938172514251a94191802130321021a942969276905292a1a251725121a064a79276504397a175a174a1a251725121a053a8718387a1)) = box17503_6_gram622_run24 := by decide +kernel

private def box17503_6_gram622_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram622_run24.bind (run row17503Orientation.signs 8 0x321021a99276a28532944253824392a1938172514251a94191802130321021a942969276905292a1a251725121a064a79276504397a1))).map Grid.toRows)
private def box17503_6_gram622_run32 : Option (Grid 11) := box17503_6_gram622_run32Rows.map Grid.ofRows
private theorem box17503_6_gram622_run32_eq : (box17503_6_gram622_run24.bind (run row17503Orientation.signs 8 0x321021a99276a28532944253824392a1938172514251a94191802130321021a942969276905292a1a251725121a064a79276504397a1)) = box17503_6_gram622_run32 := by decide +kernel

private def box17503_6_gram622_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram622_run32.bind (run row17503Orientation.signs 8 0x321021a99276a28532944253824392a1938172514251a94191802130321021a9429692769052))).map Grid.toRows)
private def box17503_6_gram622_run40 : Option (Grid 11) := box17503_6_gram622_run40Rows.map Grid.ofRows
private theorem box17503_6_gram622_run40_eq : (box17503_6_gram622_run32.bind (run row17503Orientation.signs 8 0x321021a99276a28532944253824392a1938172514251a94191802130321021a9429692769052)) = box17503_6_gram622_run40 := by decide +kernel

private def box17503_6_gram622_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram622_run40.bind (run row17503Orientation.signs 8 0x321021a99276a28532944253824392a1938172514251))).map Grid.toRows)
private def box17503_6_gram622_run48 : Option (Grid 11) := box17503_6_gram622_run48Rows.map Grid.ofRows
private theorem box17503_6_gram622_run48_eq : (box17503_6_gram622_run40.bind (run row17503Orientation.signs 8 0x321021a99276a28532944253824392a1938172514251)) = box17503_6_gram622_run48 := by decide +kernel

private def box17503_6_gram622_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram622_run48.bind (run row17503Orientation.signs 3 0x321021a99276))).map Grid.toRows)
private def box17503_6_gram622_run56 : Option (Grid 11) := box17503_6_gram622_run56Rows.map Grid.ofRows
private theorem box17503_6_gram622_run56_eq : (box17503_6_gram622_run48.bind (run row17503Orientation.signs 3 0x321021a99276)) = box17503_6_gram622_run56 := by decide +kernel

private theorem box17503_6_gram622_run : box17503_6_gram621_left.bind (run row17503Orientation.signs 59 0x321021a99276a28532944253824392a1938172514251a94191802130321021a942969276905292a1a251725121a064a79276504397a175a174a1a251725121a053a8718387a175a154a1a381a251a341a041403151a8519871a4954374a154a1438151987483954387a184a193814381a08190818031) = box17503_6_gram622_run56 :=
  run_from_eq row17503Orientation.signs 8 51 0x321021a99276a28532944253824392a1938172514251a94191802130321021a942969276905292a1a251725121a064a79276504397a175a174a1a251725121a053a8718387a175a154a1a381a251a341a041403151a8519871a4954374a154a1438151987483954387a184a193814381a08190818031 box17503_6_gram622_run0_eq (run_from_eq row17503Orientation.signs 8 43 0x321021a99276a28532944253824392a1938172514251a94191802130321021a942969276905292a1a251725121a064a79276504397a175a174a1a251725121a053a8718387a175a154a1a381a251a341a041403151a8519871a4954374a154a1438151987483 box17503_6_gram622_run8_eq (run_from_eq row17503Orientation.signs 8 35 0x321021a99276a28532944253824392a1938172514251a94191802130321021a942969276905292a1a251725121a064a79276504397a175a174a1a251725121a053a8718387a175a154a1a381a251a341a041403151a8 box17503_6_gram622_run16_eq (run_from_eq row17503Orientation.signs 8 27 0x321021a99276a28532944253824392a1938172514251a94191802130321021a942969276905292a1a251725121a064a79276504397a175a174a1a251725121a053a8718387a1 box17503_6_gram622_run24_eq (run_from_eq row17503Orientation.signs 8 19 0x321021a99276a28532944253824392a1938172514251a94191802130321021a942969276905292a1a251725121a064a79276504397a1 box17503_6_gram622_run32_eq (run_from_eq row17503Orientation.signs 8 11 0x321021a99276a28532944253824392a1938172514251a94191802130321021a9429692769052 box17503_6_gram622_run40_eq (run_from_eq row17503Orientation.signs 8 3 0x321021a99276a28532944253824392a1938172514251 box17503_6_gram622_run48_eq (box17503_6_gram622_run56_eq)))))))

def box17503_6_gram622 : Tree 11 := .close 59 0x321021a99276a28532944253824392a1938172514251a94191802130321021a942969276905292a1a251725121a064a79276504397a175a174a1a251725121a053a8718387a175a154a1a381a251a341a041403151a8519871a4954374a154a1438151987483954387a184a193814381a08190818031
private theorem box17503_6_gram622_checked : box17503_6_gram622.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram621_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram622_run (by decide +kernel)

private def box17503_6_gram623_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram621_right.bind (run row17503Orientation.signs 8 0x9352953292a153212130321032a921a953a8927697a1a2517251a34121a0519871a47183954387a175a174a154a193814381a941a041403191a851a8519871a4918474837183954387a184a1a38193814381a08184318031))).map Grid.toRows)
private def box17503_6_gram623_run0 : Option (Grid 11) := box17503_6_gram623_run0Rows.map Grid.ofRows
private theorem box17503_6_gram623_run0_eq : (box17503_6_gram621_right.bind (run row17503Orientation.signs 8 0x9352953292a153212130321032a921a953a8927697a1a2517251a34121a0519871a47183954387a175a174a154a193814381a941a041403191a851a8519871a4918474837183954387a184a1a38193814381a08184318031)) = box17503_6_gram623_run0 := by decide +kernel

private def box17503_6_gram623_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram623_run0.bind (run row17503Orientation.signs 8 0x9352953292a153212130321032a921a953a8927697a1a2517251a34121a0519871a47183954387a175a174a154a193814381a941a041403191a851a8519871a49184748371839543))).map Grid.toRows)
private def box17503_6_gram623_run8 : Option (Grid 11) := box17503_6_gram623_run8Rows.map Grid.ofRows
private theorem box17503_6_gram623_run8_eq : (box17503_6_gram623_run0.bind (run row17503Orientation.signs 8 0x9352953292a153212130321032a921a953a8927697a1a2517251a34121a0519871a47183954387a175a174a154a193814381a941a041403191a851a8519871a49184748371839543)) = box17503_6_gram623_run8 := by decide +kernel

private def box17503_6_gram623_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram623_run8.bind (run row17503Orientation.signs 8 0x9352953292a153212130321032a921a953a8927697a1a2517251a34121a0519871a47183954387a175a174a154a193814381a941a0414031))).map Grid.toRows)
private def box17503_6_gram623_run16 : Option (Grid 11) := box17503_6_gram623_run16Rows.map Grid.ofRows
private theorem box17503_6_gram623_run16_eq : (box17503_6_gram623_run8.bind (run row17503Orientation.signs 8 0x9352953292a153212130321032a921a953a8927697a1a2517251a34121a0519871a47183954387a175a174a154a193814381a941a0414031)) = box17503_6_gram623_run16 := by decide +kernel

private def box17503_6_gram623_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram623_run16.bind (run row17503Orientation.signs 8 0x9352953292a153212130321032a921a953a8927697a1a2517251a34121a0519871a47183954387a1))).map Grid.toRows)
private def box17503_6_gram623_run24 : Option (Grid 11) := box17503_6_gram623_run24Rows.map Grid.ofRows
private theorem box17503_6_gram623_run24_eq : (box17503_6_gram623_run16.bind (run row17503Orientation.signs 8 0x9352953292a153212130321032a921a953a8927697a1a2517251a34121a0519871a47183954387a1)) = box17503_6_gram623_run24 := by decide +kernel

private def box17503_6_gram623_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram623_run24.bind (run row17503Orientation.signs 8 0x9352953292a153212130321032a921a953a8927697a1a251))).map Grid.toRows)
private def box17503_6_gram623_run32 : Option (Grid 11) := box17503_6_gram623_run32Rows.map Grid.ofRows
private theorem box17503_6_gram623_run32_eq : (box17503_6_gram623_run24.bind (run row17503Orientation.signs 8 0x9352953292a153212130321032a921a953a8927697a1a251)) = box17503_6_gram623_run32 := by decide +kernel

private def box17503_6_gram623_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram623_run32.bind (run row17503Orientation.signs 4 0x9352953292a15321))).map Grid.toRows)
private def box17503_6_gram623_run40 : Option (Grid 11) := box17503_6_gram623_run40Rows.map Grid.ofRows
private theorem box17503_6_gram623_run40_eq : (box17503_6_gram623_run32.bind (run row17503Orientation.signs 4 0x9352953292a15321)) = box17503_6_gram623_run40 := by decide +kernel

private theorem box17503_6_gram623_run : box17503_6_gram621_right.bind (run row17503Orientation.signs 44 0x9352953292a153212130321032a921a953a8927697a1a2517251a34121a0519871a47183954387a175a174a154a193814381a941a041403191a851a8519871a4918474837183954387a184a1a38193814381a08184318031) = box17503_6_gram623_run40 :=
  run_from_eq row17503Orientation.signs 8 36 0x9352953292a153212130321032a921a953a8927697a1a2517251a34121a0519871a47183954387a175a174a154a193814381a941a041403191a851a8519871a4918474837183954387a184a1a38193814381a08184318031 box17503_6_gram623_run0_eq (run_from_eq row17503Orientation.signs 8 28 0x9352953292a153212130321032a921a953a8927697a1a2517251a34121a0519871a47183954387a175a174a154a193814381a941a041403191a851a8519871a49184748371839543 box17503_6_gram623_run8_eq (run_from_eq row17503Orientation.signs 8 20 0x9352953292a153212130321032a921a953a8927697a1a2517251a34121a0519871a47183954387a175a174a154a193814381a941a0414031 box17503_6_gram623_run16_eq (run_from_eq row17503Orientation.signs 8 12 0x9352953292a153212130321032a921a953a8927697a1a2517251a34121a0519871a47183954387a1 box17503_6_gram623_run24_eq (run_from_eq row17503Orientation.signs 8 4 0x9352953292a153212130321032a921a953a8927697a1a251 box17503_6_gram623_run32_eq (box17503_6_gram623_run40_eq)))))

def box17503_6_gram623 : Tree 11 := .close 44 0x9352953292a153212130321032a921a953a8927697a1a2517251a34121a0519871a47183954387a175a174a154a193814381a941a041403191a851a8519871a4918474837183954387a184a1a38193814381a08184318031
private theorem box17503_6_gram623_checked : box17503_6_gram623.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram621_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram623_run (by decide +kernel)

def box17503_6_gram621 : Tree 11 := .split 11 0x54a190a1a941903153a891a851a8a28584a1a381a081 1 8 (160261277774816) box17503_6_gram622 box17503_6_gram623
private theorem box17503_6_gram621_checked : box17503_6_gram621.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram620_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram621_run box17503_6_gram621_left_eq box17503_6_gram621_right_eq box17503_6_gram622_checked box17503_6_gram623_checked

private def box17503_6_gram624_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram620_right.bind (run row17503Orientation.signs 2 0xa94191a8))).map Grid.toRows)
private def box17503_6_gram624_run0 : Option (Grid 11) := box17503_6_gram624_run0Rows.map Grid.ofRows
private theorem box17503_6_gram624_run0_eq : (box17503_6_gram620_right.bind (run row17503Orientation.signs 2 0xa94191a8)) = box17503_6_gram624_run0 := by decide +kernel

private theorem box17503_6_gram624_run : box17503_6_gram620_right.bind (run row17503Orientation.signs 2 0xa94191a8) = box17503_6_gram624_run0 :=
  box17503_6_gram624_run0_eq

private def box17503_6_gram624_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram624_run0 0 0 1 8 (160261277774816) false).map Grid.toRows)
private def box17503_6_gram624_left : Option (Grid 11) := box17503_6_gram624_leftRows.map Grid.ofRows
private theorem box17503_6_gram624_left_eq : splitChild? row17503Orientation.signs box17503_6_gram624_run0 0 0 1 8 (160261277774816) false = box17503_6_gram624_left := by decide +kernel

private def box17503_6_gram624_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram624_run0 0 0 1 8 (160261277774816) true).map Grid.toRows)
private def box17503_6_gram624_right : Option (Grid 11) := box17503_6_gram624_rightRows.map Grid.ofRows
private theorem box17503_6_gram624_right_eq : splitChild? row17503Orientation.signs box17503_6_gram624_run0 0 0 1 8 (160261277774816) true = box17503_6_gram624_right := by decide +kernel

private def box17503_6_gram625_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram624_left.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976292a1a251725182a021a07296a28597a175a192a1a25182a0215051a850a8519871a4a943954374a154a174814381a081a03153a851a884a1a38193818031))).map Grid.toRows)
private def box17503_6_gram625_run0 : Option (Grid 11) := box17503_6_gram625_run0Rows.map Grid.ofRows
private theorem box17503_6_gram625_run0_eq : (box17503_6_gram624_left.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976292a1a251725182a021a07296a28597a175a192a1a25182a0215051a850a8519871a4a943954374a154a174814381a081a03153a851a884a1a38193818031)) = box17503_6_gram625_run0 := by decide +kernel

private def box17503_6_gram625_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram625_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976292a1a251725182a021a07296a28597a175a192a1a25182a0215051a850a8519871a4a943954374a154a174814381))).map Grid.toRows)
private def box17503_6_gram625_run8 : Option (Grid 11) := box17503_6_gram625_run8Rows.map Grid.ofRows
private theorem box17503_6_gram625_run8_eq : (box17503_6_gram625_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976292a1a251725182a021a07296a28597a175a192a1a25182a0215051a850a8519871a4a943954374a154a174814381)) = box17503_6_gram625_run8 := by decide +kernel

private def box17503_6_gram625_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram625_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976292a1a251725182a021a07296a28597a175a192a1a25182a0215051a850a8))).map Grid.toRows)
private def box17503_6_gram625_run16 : Option (Grid 11) := box17503_6_gram625_run16Rows.map Grid.ofRows
private theorem box17503_6_gram625_run16_eq : (box17503_6_gram625_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976292a1a251725182a021a07296a28597a175a192a1a25182a0215051a850a8)) = box17503_6_gram625_run16 := by decide +kernel

private def box17503_6_gram625_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram625_run16.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976292a1a251725182a021a07296a285))).map Grid.toRows)
private def box17503_6_gram625_run24 : Option (Grid 11) := box17503_6_gram625_run24Rows.map Grid.ofRows
private theorem box17503_6_gram625_run24_eq : (box17503_6_gram625_run16.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976292a1a251725182a021a07296a285)) = box17503_6_gram625_run24 := by decide +kernel

private def box17503_6_gram625_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram625_run24.bind (run row17503Orientation.signs 5 0x21a7219772969276a285))).map Grid.toRows)
private def box17503_6_gram625_run32 : Option (Grid 11) := box17503_6_gram625_run32Rows.map Grid.ofRows
private theorem box17503_6_gram625_run32_eq : (box17503_6_gram625_run24.bind (run row17503Orientation.signs 5 0x21a7219772969276a285)) = box17503_6_gram625_run32 := by decide +kernel

private theorem box17503_6_gram625_run : box17503_6_gram624_left.bind (run row17503Orientation.signs 37 0x21a7219772969276a285976292a1a251725182a021a07296a28597a175a192a1a25182a0215051a850a8519871a4a943954374a154a174814381a081a03153a851a884a1a38193818031) = box17503_6_gram625_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x21a7219772969276a285976292a1a251725182a021a07296a28597a175a192a1a25182a0215051a850a8519871a4a943954374a154a174814381a081a03153a851a884a1a38193818031 box17503_6_gram625_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x21a7219772969276a285976292a1a251725182a021a07296a28597a175a192a1a25182a0215051a850a8519871a4a943954374a154a174814381 box17503_6_gram625_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x21a7219772969276a285976292a1a251725182a021a07296a28597a175a192a1a25182a0215051a850a8 box17503_6_gram625_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x21a7219772969276a285976292a1a251725182a021a07296a285 box17503_6_gram625_run24_eq (box17503_6_gram625_run32_eq))))

def box17503_6_gram625 : Tree 11 := .close 37 0x21a7219772969276a285976292a1a251725182a021a07296a28597a175a192a1a25182a0215051a850a8519871a4a943954374a154a174814381a081a03153a851a884a1a38193818031
private theorem box17503_6_gram625_checked : box17503_6_gram625.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram624_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram625_run (by decide +kernel)

private def box17503_6_gram626_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram624_right.bind (run row17503Orientation.signs 8 0xa25171a4954375a174a154a1a341a041403151a851987453954354a19381438153a891a851a884a1a381a08184318031))).map Grid.toRows)
private def box17503_6_gram626_run0 : Option (Grid 11) := box17503_6_gram626_run0Rows.map Grid.ofRows
private theorem box17503_6_gram626_run0_eq : (box17503_6_gram624_right.bind (run row17503Orientation.signs 8 0xa25171a4954375a174a154a1a341a041403151a851987453954354a19381438153a891a851a884a1a381a08184318031)) = box17503_6_gram626_run0 := by decide +kernel

private def box17503_6_gram626_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram626_run0.bind (run row17503Orientation.signs 8 0xa25171a4954375a174a154a1a341a041403151a851987453954354a193814381))).map Grid.toRows)
private def box17503_6_gram626_run8 : Option (Grid 11) := box17503_6_gram626_run8Rows.map Grid.ofRows
private theorem box17503_6_gram626_run8_eq : (box17503_6_gram626_run0.bind (run row17503Orientation.signs 8 0xa25171a4954375a174a154a1a341a041403151a851987453954354a193814381)) = box17503_6_gram626_run8 := by decide +kernel

private def box17503_6_gram626_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram626_run8.bind (run row17503Orientation.signs 8 0xa25171a4954375a174a154a1a341a041))).map Grid.toRows)
private def box17503_6_gram626_run16 : Option (Grid 11) := box17503_6_gram626_run16Rows.map Grid.ofRows
private theorem box17503_6_gram626_run16_eq : (box17503_6_gram626_run8.bind (run row17503Orientation.signs 8 0xa25171a4954375a174a154a1a341a041)) = box17503_6_gram626_run16 := by decide +kernel

private theorem box17503_6_gram626_run : box17503_6_gram624_right.bind (run row17503Orientation.signs 24 0xa25171a4954375a174a154a1a341a041403151a851987453954354a19381438153a891a851a884a1a381a08184318031) = box17503_6_gram626_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0xa25171a4954375a174a154a1a341a041403151a851987453954354a19381438153a891a851a884a1a381a08184318031 box17503_6_gram626_run0_eq (run_from_eq row17503Orientation.signs 8 8 0xa25171a4954375a174a154a1a341a041403151a851987453954354a193814381 box17503_6_gram626_run8_eq (box17503_6_gram626_run16_eq))

private def box17503_6_gram626_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram626_run16 0 0 8 10 (-127268349708559) false).map Grid.toRows)
private def box17503_6_gram626_left : Option (Grid 11) := box17503_6_gram626_leftRows.map Grid.ofRows
private theorem box17503_6_gram626_left_eq : splitChild? row17503Orientation.signs box17503_6_gram626_run16 0 0 8 10 (-127268349708559) false = box17503_6_gram626_left := by decide +kernel

private def box17503_6_gram626_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram626_run16 0 0 8 10 (-127268349708559) true).map Grid.toRows)
private def box17503_6_gram626_right : Option (Grid 11) := box17503_6_gram626_rightRows.map Grid.ofRows
private theorem box17503_6_gram626_right_eq : splitChild? row17503Orientation.signs box17503_6_gram626_run16 0 0 8 10 (-127268349708559) true = box17503_6_gram626_right := by decide +kernel

private def box17503_6_gram627_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram626_left.bind (run row17503Orientation.signs 8 0x91839352953292a1a251325121a05120a210321021a995a89276504397a154a14381a2517251a94121a053a891a851a8718387a184a140a1a381a081a25121a0))).map Grid.toRows)
private def box17503_6_gram627_run0 : Option (Grid 11) := box17503_6_gram627_run0Rows.map Grid.ofRows
private theorem box17503_6_gram627_run0_eq : (box17503_6_gram626_left.bind (run row17503Orientation.signs 8 0x91839352953292a1a251325121a05120a210321021a995a89276504397a154a14381a2517251a94121a053a891a851a8718387a184a140a1a381a081a25121a0)) = box17503_6_gram627_run0 := by decide +kernel

private def box17503_6_gram627_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram627_run0.bind (run row17503Orientation.signs 8 0x91839352953292a1a251325121a05120a210321021a995a89276504397a154a14381a2517251a94121a053a891a851a8))).map Grid.toRows)
private def box17503_6_gram627_run8 : Option (Grid 11) := box17503_6_gram627_run8Rows.map Grid.ofRows
private theorem box17503_6_gram627_run8_eq : (box17503_6_gram627_run0.bind (run row17503Orientation.signs 8 0x91839352953292a1a251325121a05120a210321021a995a89276504397a154a14381a2517251a94121a053a891a851a8)) = box17503_6_gram627_run8 := by decide +kernel

private def box17503_6_gram627_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram627_run8.bind (run row17503Orientation.signs 8 0x91839352953292a1a251325121a05120a210321021a995a89276504397a154a1))).map Grid.toRows)
private def box17503_6_gram627_run16 : Option (Grid 11) := box17503_6_gram627_run16Rows.map Grid.ofRows
private theorem box17503_6_gram627_run16_eq : (box17503_6_gram627_run8.bind (run row17503Orientation.signs 8 0x91839352953292a1a251325121a05120a210321021a995a89276504397a154a1)) = box17503_6_gram627_run16 := by decide +kernel

private def box17503_6_gram627_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram627_run16.bind (run row17503Orientation.signs 8 0x91839352953292a1a251325121a05120))).map Grid.toRows)
private def box17503_6_gram627_run24 : Option (Grid 11) := box17503_6_gram627_run24Rows.map Grid.ofRows
private theorem box17503_6_gram627_run24_eq : (box17503_6_gram627_run16.bind (run row17503Orientation.signs 8 0x91839352953292a1a251325121a05120)) = box17503_6_gram627_run24 := by decide +kernel

private theorem box17503_6_gram627_run : box17503_6_gram626_left.bind (run row17503Orientation.signs 32 0x91839352953292a1a251325121a05120a210321021a995a89276504397a154a14381a2517251a94121a053a891a851a8718387a184a140a1a381a081a25121a0) = box17503_6_gram627_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x91839352953292a1a251325121a05120a210321021a995a89276504397a154a14381a2517251a94121a053a891a851a8718387a184a140a1a381a081a25121a0 box17503_6_gram627_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x91839352953292a1a251325121a05120a210321021a995a89276504397a154a14381a2517251a94121a053a891a851a8 box17503_6_gram627_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x91839352953292a1a251325121a05120a210321021a995a89276504397a154a1 box17503_6_gram627_run16_eq (box17503_6_gram627_run24_eq)))

def box17503_6_gram627 : Tree 11 := .close 32 0x91839352953292a1a251325121a05120a210321021a995a89276504397a154a14381a2517251a94121a053a891a851a8718387a184a140a1a381a081a25121a0
private theorem box17503_6_gram627_checked : box17503_6_gram627.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram626_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram627_run (by decide +kernel)

private def box17503_6_gram628_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram626_right.bind (run row17503Orientation.signs 8 0xa21021a9927691a497a1a2517251a94121a091a851a8a985a081))).map Grid.toRows)
private def box17503_6_gram628_run0 : Option (Grid 11) := box17503_6_gram628_run0Rows.map Grid.ofRows
private theorem box17503_6_gram628_run0_eq : (box17503_6_gram626_right.bind (run row17503Orientation.signs 8 0xa21021a9927691a497a1a2517251a94121a091a851a8a985a081)) = box17503_6_gram628_run0 := by decide +kernel

private def box17503_6_gram628_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram628_run0.bind (run row17503Orientation.signs 5 0xa21021a9927691a497a1))).map Grid.toRows)
private def box17503_6_gram628_run8 : Option (Grid 11) := box17503_6_gram628_run8Rows.map Grid.ofRows
private theorem box17503_6_gram628_run8_eq : (box17503_6_gram628_run0.bind (run row17503Orientation.signs 5 0xa21021a9927691a497a1)) = box17503_6_gram628_run8 := by decide +kernel

private theorem box17503_6_gram628_run : box17503_6_gram626_right.bind (run row17503Orientation.signs 13 0xa21021a9927691a497a1a2517251a94121a091a851a8a985a081) = box17503_6_gram628_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0xa21021a9927691a497a1a2517251a94121a091a851a8a985a081 box17503_6_gram628_run0_eq (box17503_6_gram628_run8_eq)

def box17503_6_gram628 : Tree 11 := .close 13 0xa21021a9927691a497a1a2517251a94121a091a851a8a985a081
private theorem box17503_6_gram628_checked : box17503_6_gram628.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram626_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram628_run (by decide +kernel)

def box17503_6_gram626 : Tree 11 := .split 24 0xa25171a4954375a174a154a1a341a041403151a851987453954354a19381438153a891a851a884a1a381a08184318031 8 10 (-127268349708559) box17503_6_gram627 box17503_6_gram628
private theorem box17503_6_gram626_checked : box17503_6_gram626.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram624_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram626_run box17503_6_gram626_left_eq box17503_6_gram626_right_eq box17503_6_gram627_checked box17503_6_gram628_checked

def box17503_6_gram624 : Tree 11 := .split 2 0xa94191a8 1 8 (160261277774816) box17503_6_gram625 box17503_6_gram626
private theorem box17503_6_gram624_checked : box17503_6_gram624.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram620_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram624_run box17503_6_gram624_left_eq box17503_6_gram624_right_eq box17503_6_gram625_checked box17503_6_gram626_checked

def box17503_6_gram620 : Tree 11 := .split 1 0x75a1 8 10 (-133628207861628) box17503_6_gram621 box17503_6_gram624
private theorem box17503_6_gram620_checked : box17503_6_gram620.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram619_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram620_run box17503_6_gram620_left_eq box17503_6_gram620_right_eq box17503_6_gram621_checked box17503_6_gram624_checked

private def box17503_6_gram629_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram619_right.bind (run row17503Orientation.signs 8 0x4381903175a891a891a451a487a184a1a081))).map Grid.toRows)
private def box17503_6_gram629_run0 : Option (Grid 11) := box17503_6_gram629_run0Rows.map Grid.ofRows
private theorem box17503_6_gram629_run0_eq : (box17503_6_gram619_right.bind (run row17503Orientation.signs 8 0x4381903175a891a891a451a487a184a1a081)) = box17503_6_gram629_run0 := by decide +kernel

private def box17503_6_gram629_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram629_run0.bind (run row17503Orientation.signs 1 0x4381))).map Grid.toRows)
private def box17503_6_gram629_run8 : Option (Grid 11) := box17503_6_gram629_run8Rows.map Grid.ofRows
private theorem box17503_6_gram629_run8_eq : (box17503_6_gram629_run0.bind (run row17503Orientation.signs 1 0x4381)) = box17503_6_gram629_run8 := by decide +kernel

private theorem box17503_6_gram629_run : box17503_6_gram619_right.bind (run row17503Orientation.signs 9 0x4381903175a891a891a451a487a184a1a081) = box17503_6_gram629_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x4381903175a891a891a451a487a184a1a081 box17503_6_gram629_run0_eq (box17503_6_gram629_run8_eq)

private def box17503_6_gram629_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram629_run8 0 0 8 10 (-133628207861628) false).map Grid.toRows)
private def box17503_6_gram629_left : Option (Grid 11) := box17503_6_gram629_leftRows.map Grid.ofRows
private theorem box17503_6_gram629_left_eq : splitChild? row17503Orientation.signs box17503_6_gram629_run8 0 0 8 10 (-133628207861628) false = box17503_6_gram629_left := by decide +kernel

private def box17503_6_gram629_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram629_run8 0 0 8 10 (-133628207861628) true).map Grid.toRows)
private def box17503_6_gram629_right : Option (Grid 11) := box17503_6_gram629_rightRows.map Grid.ofRows
private theorem box17503_6_gram629_right_eq : splitChild? row17503Orientation.signs box17503_6_gram629_run8 0 0 8 10 (-133628207861628) true = box17503_6_gram629_right := by decide +kernel

private def box17503_6_gram630_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram629_left.bind (run row17503Orientation.signs 8 0x60316130632063103210217661946480612060526571725161205043605275a154a1657151986194718387a175a1403164a961a995a850a8519871a49543504374a154a193814381a94153a891a851a87483718387a184a140a1a381a081))).map Grid.toRows)
private def box17503_6_gram630_run0 : Option (Grid 11) := box17503_6_gram630_run0Rows.map Grid.ofRows
private theorem box17503_6_gram630_run0_eq : (box17503_6_gram629_left.bind (run row17503Orientation.signs 8 0x60316130632063103210217661946480612060526571725161205043605275a154a1657151986194718387a175a1403164a961a995a850a8519871a49543504374a154a193814381a94153a891a851a87483718387a184a140a1a381a081)) = box17503_6_gram630_run0 := by decide +kernel

private def box17503_6_gram630_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram630_run0.bind (run row17503Orientation.signs 8 0x60316130632063103210217661946480612060526571725161205043605275a154a1657151986194718387a175a1403164a961a995a850a8519871a49543504374a154a193814381a94153a891a8))).map Grid.toRows)
private def box17503_6_gram630_run8 : Option (Grid 11) := box17503_6_gram630_run8Rows.map Grid.ofRows
private theorem box17503_6_gram630_run8_eq : (box17503_6_gram630_run0.bind (run row17503Orientation.signs 8 0x60316130632063103210217661946480612060526571725161205043605275a154a1657151986194718387a175a1403164a961a995a850a8519871a49543504374a154a193814381a94153a891a8)) = box17503_6_gram630_run8 := by decide +kernel

private def box17503_6_gram630_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram630_run8.bind (run row17503Orientation.signs 8 0x60316130632063103210217661946480612060526571725161205043605275a154a1657151986194718387a175a1403164a961a995a850a8519871a49543))).map Grid.toRows)
private def box17503_6_gram630_run16 : Option (Grid 11) := box17503_6_gram630_run16Rows.map Grid.ofRows
private theorem box17503_6_gram630_run16_eq : (box17503_6_gram630_run8.bind (run row17503Orientation.signs 8 0x60316130632063103210217661946480612060526571725161205043605275a154a1657151986194718387a175a1403164a961a995a850a8519871a49543)) = box17503_6_gram630_run16 := by decide +kernel

private def box17503_6_gram630_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram630_run16.bind (run row17503Orientation.signs 8 0x60316130632063103210217661946480612060526571725161205043605275a154a1657151986194718387a175a1))).map Grid.toRows)
private def box17503_6_gram630_run24 : Option (Grid 11) := box17503_6_gram630_run24Rows.map Grid.ofRows
private theorem box17503_6_gram630_run24_eq : (box17503_6_gram630_run16.bind (run row17503Orientation.signs 8 0x60316130632063103210217661946480612060526571725161205043605275a154a1657151986194718387a175a1)) = box17503_6_gram630_run24 := by decide +kernel

private def box17503_6_gram630_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram630_run24.bind (run row17503Orientation.signs 8 0x603161306320631032102176619464806120605265717251612050436052))).map Grid.toRows)
private def box17503_6_gram630_run32 : Option (Grid 11) := box17503_6_gram630_run32Rows.map Grid.ofRows
private theorem box17503_6_gram630_run32_eq : (box17503_6_gram630_run24.bind (run row17503Orientation.signs 8 0x603161306320631032102176619464806120605265717251612050436052)) = box17503_6_gram630_run32 := by decide +kernel

private def box17503_6_gram630_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram630_run32.bind (run row17503Orientation.signs 7 0x6031613063206310321021766194))).map Grid.toRows)
private def box17503_6_gram630_run40 : Option (Grid 11) := box17503_6_gram630_run40Rows.map Grid.ofRows
private theorem box17503_6_gram630_run40_eq : (box17503_6_gram630_run32.bind (run row17503Orientation.signs 7 0x6031613063206310321021766194)) = box17503_6_gram630_run40 := by decide +kernel

private theorem box17503_6_gram630_run : box17503_6_gram629_left.bind (run row17503Orientation.signs 47 0x60316130632063103210217661946480612060526571725161205043605275a154a1657151986194718387a175a1403164a961a995a850a8519871a49543504374a154a193814381a94153a891a851a87483718387a184a140a1a381a081) = box17503_6_gram630_run40 :=
  run_from_eq row17503Orientation.signs 8 39 0x60316130632063103210217661946480612060526571725161205043605275a154a1657151986194718387a175a1403164a961a995a850a8519871a49543504374a154a193814381a94153a891a851a87483718387a184a140a1a381a081 box17503_6_gram630_run0_eq (run_from_eq row17503Orientation.signs 8 31 0x60316130632063103210217661946480612060526571725161205043605275a154a1657151986194718387a175a1403164a961a995a850a8519871a49543504374a154a193814381a94153a891a8 box17503_6_gram630_run8_eq (run_from_eq row17503Orientation.signs 8 23 0x60316130632063103210217661946480612060526571725161205043605275a154a1657151986194718387a175a1403164a961a995a850a8519871a49543 box17503_6_gram630_run16_eq (run_from_eq row17503Orientation.signs 8 15 0x60316130632063103210217661946480612060526571725161205043605275a154a1657151986194718387a175a1 box17503_6_gram630_run24_eq (run_from_eq row17503Orientation.signs 8 7 0x603161306320631032102176619464806120605265717251612050436052 box17503_6_gram630_run32_eq (box17503_6_gram630_run40_eq)))))

def box17503_6_gram630 : Tree 11 := .close 47 0x60316130632063103210217661946480612060526571725161205043605275a154a1657151986194718387a175a1403164a961a995a850a8519871a49543504374a154a193814381a94153a891a851a87483718387a184a140a1a381a081
private theorem box17503_6_gram630_checked : box17503_6_gram630.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram629_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram630_run (by decide +kernel)

private def box17503_6_gram631_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram629_right.bind (run row17503Orientation.signs 7 0x54a190a1a94153a891a851a8a381))).map Grid.toRows)
private def box17503_6_gram631_run0 : Option (Grid 11) := box17503_6_gram631_run0Rows.map Grid.ofRows
private theorem box17503_6_gram631_run0_eq : (box17503_6_gram629_right.bind (run row17503Orientation.signs 7 0x54a190a1a94153a891a851a8a381)) = box17503_6_gram631_run0 := by decide +kernel

private theorem box17503_6_gram631_run : box17503_6_gram629_right.bind (run row17503Orientation.signs 7 0x54a190a1a94153a891a851a8a381) = box17503_6_gram631_run0 :=
  box17503_6_gram631_run0_eq

private def box17503_6_gram631_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram631_run0 0 0 1 8 (160261277774816) false).map Grid.toRows)
private def box17503_6_gram631_left : Option (Grid 11) := box17503_6_gram631_leftRows.map Grid.ofRows
private theorem box17503_6_gram631_left_eq : splitChild? row17503Orientation.signs box17503_6_gram631_run0 0 0 1 8 (160261277774816) false = box17503_6_gram631_left := by decide +kernel

private def box17503_6_gram631_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram631_run0 0 0 1 8 (160261277774816) true).map Grid.toRows)
private def box17503_6_gram631_right : Option (Grid 11) := box17503_6_gram631_rightRows.map Grid.ofRows
private theorem box17503_6_gram631_right_eq : splitChild? row17503Orientation.signs box17503_6_gram631_run0 0 0 1 8 (160261277774816) true = box17503_6_gram631_right := by decide +kernel

private def box17503_6_gram632_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram631_left.bind (run row17503Orientation.signs 8 0x9276a251725197a175a12150519871839543504387a154a1519871a4954374a154a143814081745153a851a851987183954384a1a381938190818031))).map Grid.toRows)
private def box17503_6_gram632_run0 : Option (Grid 11) := box17503_6_gram632_run0Rows.map Grid.ofRows
private theorem box17503_6_gram632_run0_eq : (box17503_6_gram631_left.bind (run row17503Orientation.signs 8 0x9276a251725197a175a12150519871839543504387a154a1519871a4954374a154a143814081745153a851a851987183954384a1a381938190818031)) = box17503_6_gram632_run0 := by decide +kernel

private def box17503_6_gram632_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram632_run0.bind (run row17503Orientation.signs 8 0x9276a251725197a175a12150519871839543504387a154a1519871a4954374a154a143814081745153a851a8))).map Grid.toRows)
private def box17503_6_gram632_run8 : Option (Grid 11) := box17503_6_gram632_run8Rows.map Grid.ofRows
private theorem box17503_6_gram632_run8_eq : (box17503_6_gram632_run0.bind (run row17503Orientation.signs 8 0x9276a251725197a175a12150519871839543504387a154a1519871a4954374a154a143814081745153a851a8)) = box17503_6_gram632_run8 := by decide +kernel

private def box17503_6_gram632_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram632_run8.bind (run row17503Orientation.signs 8 0x9276a251725197a175a12150519871839543504387a154a1519871a4))).map Grid.toRows)
private def box17503_6_gram632_run16 : Option (Grid 11) := box17503_6_gram632_run16Rows.map Grid.ofRows
private theorem box17503_6_gram632_run16_eq : (box17503_6_gram632_run8.bind (run row17503Orientation.signs 8 0x9276a251725197a175a12150519871839543504387a154a1519871a4)) = box17503_6_gram632_run16 := by decide +kernel

private def box17503_6_gram632_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram632_run16.bind (run row17503Orientation.signs 6 0x9276a251725197a175a12150))).map Grid.toRows)
private def box17503_6_gram632_run24 : Option (Grid 11) := box17503_6_gram632_run24Rows.map Grid.ofRows
private theorem box17503_6_gram632_run24_eq : (box17503_6_gram632_run16.bind (run row17503Orientation.signs 6 0x9276a251725197a175a12150)) = box17503_6_gram632_run24 := by decide +kernel

private theorem box17503_6_gram632_run : box17503_6_gram631_left.bind (run row17503Orientation.signs 30 0x9276a251725197a175a12150519871839543504387a154a1519871a4954374a154a143814081745153a851a851987183954384a1a381938190818031) = box17503_6_gram632_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x9276a251725197a175a12150519871839543504387a154a1519871a4954374a154a143814081745153a851a851987183954384a1a381938190818031 box17503_6_gram632_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x9276a251725197a175a12150519871839543504387a154a1519871a4954374a154a143814081745153a851a8 box17503_6_gram632_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x9276a251725197a175a12150519871839543504387a154a1519871a4 box17503_6_gram632_run16_eq (box17503_6_gram632_run24_eq)))

private def box17503_6_gram632_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram632_run24 0 0 1 10 (114548633402418) false).map Grid.toRows)
private def box17503_6_gram632_left : Option (Grid 11) := box17503_6_gram632_leftRows.map Grid.ofRows
private theorem box17503_6_gram632_left_eq : splitChild? row17503Orientation.signs box17503_6_gram632_run24 0 0 1 10 (114548633402418) false = box17503_6_gram632_left := by decide +kernel

private def box17503_6_gram632_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram632_run24 0 0 1 10 (114548633402418) true).map Grid.toRows)
private def box17503_6_gram632_right : Option (Grid 11) := box17503_6_gram632_rightRows.map Grid.ofRows
private theorem box17503_6_gram632_right_eq : splitChild? row17503Orientation.signs box17503_6_gram632_run24 0 0 1 10 (114548633402418) true = box17503_6_gram632_right := by decide +kernel

private def box17503_6_gram633_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram632_left.bind (run row17503Orientation.signs 8 0x8094409390a2905292a1a251a94121a0918051a89276905297a184a192a140a1a081a251a041))).map Grid.toRows)
private def box17503_6_gram633_run0 : Option (Grid 11) := box17503_6_gram633_run0Rows.map Grid.ofRows
private theorem box17503_6_gram633_run0_eq : (box17503_6_gram632_left.bind (run row17503Orientation.signs 8 0x8094409390a2905292a1a251a94121a0918051a89276905297a184a192a140a1a081a251a041)) = box17503_6_gram633_run0 := by decide +kernel

private def box17503_6_gram633_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram633_run0.bind (run row17503Orientation.signs 8 0x8094409390a2905292a1a251a94121a0918051a89276))).map Grid.toRows)
private def box17503_6_gram633_run8 : Option (Grid 11) := box17503_6_gram633_run8Rows.map Grid.ofRows
private theorem box17503_6_gram633_run8_eq : (box17503_6_gram633_run0.bind (run row17503Orientation.signs 8 0x8094409390a2905292a1a251a94121a0918051a89276)) = box17503_6_gram633_run8 := by decide +kernel

private def box17503_6_gram633_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram633_run8.bind (run row17503Orientation.signs 3 0x8094409390a2))).map Grid.toRows)
private def box17503_6_gram633_run16 : Option (Grid 11) := box17503_6_gram633_run16Rows.map Grid.ofRows
private theorem box17503_6_gram633_run16_eq : (box17503_6_gram633_run8.bind (run row17503Orientation.signs 3 0x8094409390a2)) = box17503_6_gram633_run16 := by decide +kernel

private theorem box17503_6_gram633_run : box17503_6_gram632_left.bind (run row17503Orientation.signs 19 0x8094409390a2905292a1a251a94121a0918051a89276905297a184a192a140a1a081a251a041) = box17503_6_gram633_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x8094409390a2905292a1a251a94121a0918051a89276905297a184a192a140a1a081a251a041 box17503_6_gram633_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x8094409390a2905292a1a251a94121a0918051a89276 box17503_6_gram633_run8_eq (box17503_6_gram633_run16_eq))

def box17503_6_gram633 : Tree 11 := .close 19 0x8094409390a2905292a1a251a94121a0918051a89276905297a184a192a140a1a081a251a041
private theorem box17503_6_gram633_checked : box17503_6_gram633.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram632_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram633_run (by decide +kernel)

private def box17503_6_gram634_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram632_right.bind (run row17503Orientation.signs 8 0x21a921a7a29772969276976297a192a1a2517251a94121a091a851a891a471a4718387a1a081a031))).map Grid.toRows)
private def box17503_6_gram634_run0 : Option (Grid 11) := box17503_6_gram634_run0Rows.map Grid.ofRows
private theorem box17503_6_gram634_run0_eq : (box17503_6_gram632_right.bind (run row17503Orientation.signs 8 0x21a921a7a29772969276976297a192a1a2517251a94121a091a851a891a471a4718387a1a081a031)) = box17503_6_gram634_run0 := by decide +kernel

private def box17503_6_gram634_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram634_run0.bind (run row17503Orientation.signs 8 0x21a921a7a29772969276976297a192a1a2517251a94121a0))).map Grid.toRows)
private def box17503_6_gram634_run8 : Option (Grid 11) := box17503_6_gram634_run8Rows.map Grid.ofRows
private theorem box17503_6_gram634_run8_eq : (box17503_6_gram634_run0.bind (run row17503Orientation.signs 8 0x21a921a7a29772969276976297a192a1a2517251a94121a0)) = box17503_6_gram634_run8 := by decide +kernel

private def box17503_6_gram634_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram634_run8.bind (run row17503Orientation.signs 4 0x21a921a7a2977296))).map Grid.toRows)
private def box17503_6_gram634_run16 : Option (Grid 11) := box17503_6_gram634_run16Rows.map Grid.ofRows
private theorem box17503_6_gram634_run16_eq : (box17503_6_gram634_run8.bind (run row17503Orientation.signs 4 0x21a921a7a2977296)) = box17503_6_gram634_run16 := by decide +kernel

private theorem box17503_6_gram634_run : box17503_6_gram632_right.bind (run row17503Orientation.signs 20 0x21a921a7a29772969276976297a192a1a2517251a94121a091a851a891a471a4718387a1a081a031) = box17503_6_gram634_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x21a921a7a29772969276976297a192a1a2517251a94121a091a851a891a471a4718387a1a081a031 box17503_6_gram634_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x21a921a7a29772969276976297a192a1a2517251a94121a0 box17503_6_gram634_run8_eq (box17503_6_gram634_run16_eq))

def box17503_6_gram634 : Tree 11 := .close 20 0x21a921a7a29772969276976297a192a1a2517251a94121a091a851a891a471a4718387a1a081a031
private theorem box17503_6_gram634_checked : box17503_6_gram634.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram632_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram634_run (by decide +kernel)

def box17503_6_gram632 : Tree 11 := .split 30 0x9276a251725197a175a12150519871839543504387a154a1519871a4954374a154a143814081745153a851a851987183954384a1a381938190818031 1 10 (114548633402418) box17503_6_gram633 box17503_6_gram634
private theorem box17503_6_gram632_checked : box17503_6_gram632.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram631_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram632_run box17503_6_gram632_left_eq box17503_6_gram632_right_eq box17503_6_gram633_checked box17503_6_gram634_checked

private def box17503_6_gram635_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram631_right.bind (run row17503Orientation.signs 8 0x869086409076605297a170a19781657161205198619471835043605287a175a154a1403164a995a8519871a49543504374a154a1938143817451a941403153a891a851a8718387a184a140a1a3814381a0818431))).map Grid.toRows)
private def box17503_6_gram635_run0 : Option (Grid 11) := box17503_6_gram635_run0Rows.map Grid.ofRows
private theorem box17503_6_gram635_run0_eq : (box17503_6_gram631_right.bind (run row17503Orientation.signs 8 0x869086409076605297a170a19781657161205198619471835043605287a175a154a1403164a995a8519871a49543504374a154a1938143817451a941403153a891a851a8718387a184a140a1a3814381a0818431)) = box17503_6_gram635_run0 := by decide +kernel

private def box17503_6_gram635_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram635_run0.bind (run row17503Orientation.signs 8 0x869086409076605297a170a19781657161205198619471835043605287a175a154a1403164a995a8519871a49543504374a154a1938143817451a941403153a891a851a8))).map Grid.toRows)
private def box17503_6_gram635_run8 : Option (Grid 11) := box17503_6_gram635_run8Rows.map Grid.ofRows
private theorem box17503_6_gram635_run8_eq : (box17503_6_gram635_run0.bind (run row17503Orientation.signs 8 0x869086409076605297a170a19781657161205198619471835043605287a175a154a1403164a995a8519871a49543504374a154a1938143817451a941403153a891a851a8)) = box17503_6_gram635_run8 := by decide +kernel

private def box17503_6_gram635_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram635_run8.bind (run row17503Orientation.signs 8 0x869086409076605297a170a19781657161205198619471835043605287a175a154a1403164a995a8519871a49543504374a154a1))).map Grid.toRows)
private def box17503_6_gram635_run16 : Option (Grid 11) := box17503_6_gram635_run16Rows.map Grid.ofRows
private theorem box17503_6_gram635_run16_eq : (box17503_6_gram635_run8.bind (run row17503Orientation.signs 8 0x869086409076605297a170a19781657161205198619471835043605287a175a154a1403164a995a8519871a49543504374a154a1)) = box17503_6_gram635_run16 := by decide +kernel

private def box17503_6_gram635_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram635_run16.bind (run row17503Orientation.signs 8 0x869086409076605297a170a19781657161205198619471835043605287a175a154a14031))).map Grid.toRows)
private def box17503_6_gram635_run24 : Option (Grid 11) := box17503_6_gram635_run24Rows.map Grid.ofRows
private theorem box17503_6_gram635_run24_eq : (box17503_6_gram635_run16.bind (run row17503Orientation.signs 8 0x869086409076605297a170a19781657161205198619471835043605287a175a154a14031)) = box17503_6_gram635_run24 := by decide +kernel

private def box17503_6_gram635_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram635_run24.bind (run row17503Orientation.signs 8 0x869086409076605297a170a19781657161205198))).map Grid.toRows)
private def box17503_6_gram635_run32 : Option (Grid 11) := box17503_6_gram635_run32Rows.map Grid.ofRows
private theorem box17503_6_gram635_run32_eq : (box17503_6_gram635_run24.bind (run row17503Orientation.signs 8 0x869086409076605297a170a19781657161205198)) = box17503_6_gram635_run32 := by decide +kernel

private def box17503_6_gram635_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram635_run32.bind (run row17503Orientation.signs 2 0x86908640))).map Grid.toRows)
private def box17503_6_gram635_run40 : Option (Grid 11) := box17503_6_gram635_run40Rows.map Grid.ofRows
private theorem box17503_6_gram635_run40_eq : (box17503_6_gram635_run32.bind (run row17503Orientation.signs 2 0x86908640)) = box17503_6_gram635_run40 := by decide +kernel

private theorem box17503_6_gram635_run : box17503_6_gram631_right.bind (run row17503Orientation.signs 42 0x869086409076605297a170a19781657161205198619471835043605287a175a154a1403164a995a8519871a49543504374a154a1938143817451a941403153a891a851a8718387a184a140a1a3814381a0818431) = box17503_6_gram635_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x869086409076605297a170a19781657161205198619471835043605287a175a154a1403164a995a8519871a49543504374a154a1938143817451a941403153a891a851a8718387a184a140a1a3814381a0818431 box17503_6_gram635_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x869086409076605297a170a19781657161205198619471835043605287a175a154a1403164a995a8519871a49543504374a154a1938143817451a941403153a891a851a8 box17503_6_gram635_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x869086409076605297a170a19781657161205198619471835043605287a175a154a1403164a995a8519871a49543504374a154a1 box17503_6_gram635_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x869086409076605297a170a19781657161205198619471835043605287a175a154a14031 box17503_6_gram635_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x869086409076605297a170a19781657161205198 box17503_6_gram635_run32_eq (box17503_6_gram635_run40_eq)))))

def box17503_6_gram635 : Tree 11 := .close 42 0x869086409076605297a170a19781657161205198619471835043605287a175a154a1403164a995a8519871a49543504374a154a1938143817451a941403153a891a851a8718387a184a140a1a3814381a0818431
private theorem box17503_6_gram635_checked : box17503_6_gram635.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram631_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram635_run (by decide +kernel)

def box17503_6_gram631 : Tree 11 := .split 7 0x54a190a1a94153a891a851a8a381 1 8 (160261277774816) box17503_6_gram632 box17503_6_gram635
private theorem box17503_6_gram631_checked : box17503_6_gram631.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram629_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram631_run box17503_6_gram631_left_eq box17503_6_gram631_right_eq box17503_6_gram632_checked box17503_6_gram635_checked

def box17503_6_gram629 : Tree 11 := .split 9 0x4381903175a891a891a451a487a184a1a081 8 10 (-133628207861628) box17503_6_gram630 box17503_6_gram631
private theorem box17503_6_gram629_checked : box17503_6_gram629.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram619_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram629_run box17503_6_gram629_left_eq box17503_6_gram629_right_eq box17503_6_gram630_checked box17503_6_gram631_checked

def box17503_6_gram619 : Tree 11 := .split 4 0x75a851a893818031 1 10 (108188775249349) box17503_6_gram620 box17503_6_gram629
private theorem box17503_6_gram619_checked : box17503_6_gram619.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram618_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram619_run box17503_6_gram619_left_eq box17503_6_gram619_right_eq box17503_6_gram620_checked box17503_6_gram629_checked

private def box17503_6_gram636_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram618_right.bind (run row17503Orientation.signs 4 0x75a851a8a0818431))).map Grid.toRows)
private def box17503_6_gram636_run0 : Option (Grid 11) := box17503_6_gram636_run0Rows.map Grid.ofRows
private theorem box17503_6_gram636_run0_eq : (box17503_6_gram618_right.bind (run row17503Orientation.signs 4 0x75a851a8a0818431)) = box17503_6_gram636_run0 := by decide +kernel

private theorem box17503_6_gram636_run : box17503_6_gram618_right.bind (run row17503Orientation.signs 4 0x75a851a8a0818431) = box17503_6_gram636_run0 :=
  box17503_6_gram636_run0_eq

private def box17503_6_gram636_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram636_run0 0 0 1 10 (108188775249349) false).map Grid.toRows)
private def box17503_6_gram636_left : Option (Grid 11) := box17503_6_gram636_leftRows.map Grid.ofRows
private theorem box17503_6_gram636_left_eq : splitChild? row17503Orientation.signs box17503_6_gram636_run0 0 0 1 10 (108188775249349) false = box17503_6_gram636_left := by decide +kernel

private def box17503_6_gram636_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram636_run0 0 0 1 10 (108188775249349) true).map Grid.toRows)
private def box17503_6_gram636_right : Option (Grid 11) := box17503_6_gram636_rightRows.map Grid.ofRows
private theorem box17503_6_gram636_right_eq : splitChild? row17503Orientation.signs box17503_6_gram636_run0 0 0 1 10 (108188775249349) true = box17503_6_gram636_right := by decide +kernel

private def box17503_6_gram637_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram636_left.bind (run row17503Orientation.signs 8 0xa310a041403154a1438151a875a184a1))).map Grid.toRows)
private def box17503_6_gram637_run0 : Option (Grid 11) := box17503_6_gram637_run0Rows.map Grid.ofRows
private theorem box17503_6_gram637_run0_eq : (box17503_6_gram636_left.bind (run row17503Orientation.signs 8 0xa310a041403154a1438151a875a184a1)) = box17503_6_gram637_run0 := by decide +kernel

private theorem box17503_6_gram637_run : box17503_6_gram636_left.bind (run row17503Orientation.signs 8 0xa310a041403154a1438151a875a184a1) = box17503_6_gram637_run0 :=
  box17503_6_gram637_run0_eq

private def box17503_6_gram637_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram637_run0 0 0 8 10 (-133628207861628) false).map Grid.toRows)
private def box17503_6_gram637_left : Option (Grid 11) := box17503_6_gram637_leftRows.map Grid.ofRows
private theorem box17503_6_gram637_left_eq : splitChild? row17503Orientation.signs box17503_6_gram637_run0 0 0 8 10 (-133628207861628) false = box17503_6_gram637_left := by decide +kernel

private def box17503_6_gram637_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram637_run0 0 0 8 10 (-133628207861628) true).map Grid.toRows)
private def box17503_6_gram637_right : Option (Grid 11) := box17503_6_gram637_rightRows.map Grid.ofRows
private theorem box17503_6_gram637_right_eq : splitChild? row17503Orientation.signs box17503_6_gram637_run0 0 0 8 10 (-133628207861628) true = box17503_6_gram637_right := by decide +kernel

private def box17503_6_gram638_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram637_left.bind (run row17503Orientation.signs 8 0x21766194218372a13281a2512130321064a961a932a8519882a5954354a19381a94121a0a310a21053a891a851a8a285a081))).map Grid.toRows)
private def box17503_6_gram638_run0 : Option (Grid 11) := box17503_6_gram638_run0Rows.map Grid.ofRows
private theorem box17503_6_gram638_run0_eq : (box17503_6_gram637_left.bind (run row17503Orientation.signs 8 0x21766194218372a13281a2512130321064a961a932a8519882a5954354a19381a94121a0a310a21053a891a851a8a285a081)) = box17503_6_gram638_run0 := by decide +kernel

private def box17503_6_gram638_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram638_run0.bind (run row17503Orientation.signs 8 0x21766194218372a13281a2512130321064a961a932a8519882a5954354a19381a941))).map Grid.toRows)
private def box17503_6_gram638_run8 : Option (Grid 11) := box17503_6_gram638_run8Rows.map Grid.ofRows
private theorem box17503_6_gram638_run8_eq : (box17503_6_gram638_run0.bind (run row17503Orientation.signs 8 0x21766194218372a13281a2512130321064a961a932a8519882a5954354a19381a941)) = box17503_6_gram638_run8 := by decide +kernel

private def box17503_6_gram638_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram638_run8.bind (run row17503Orientation.signs 8 0x21766194218372a13281a2512130321064a9))).map Grid.toRows)
private def box17503_6_gram638_run16 : Option (Grid 11) := box17503_6_gram638_run16Rows.map Grid.ofRows
private theorem box17503_6_gram638_run16_eq : (box17503_6_gram638_run8.bind (run row17503Orientation.signs 8 0x21766194218372a13281a2512130321064a9)) = box17503_6_gram638_run16 := by decide +kernel

private def box17503_6_gram638_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram638_run16.bind (run row17503Orientation.signs 1 0x2176))).map Grid.toRows)
private def box17503_6_gram638_run24 : Option (Grid 11) := box17503_6_gram638_run24Rows.map Grid.ofRows
private theorem box17503_6_gram638_run24_eq : (box17503_6_gram638_run16.bind (run row17503Orientation.signs 1 0x2176)) = box17503_6_gram638_run24 := by decide +kernel

private theorem box17503_6_gram638_run : box17503_6_gram637_left.bind (run row17503Orientation.signs 25 0x21766194218372a13281a2512130321064a961a932a8519882a5954354a19381a94121a0a310a21053a891a851a8a285a081) = box17503_6_gram638_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x21766194218372a13281a2512130321064a961a932a8519882a5954354a19381a94121a0a310a21053a891a851a8a285a081 box17503_6_gram638_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x21766194218372a13281a2512130321064a961a932a8519882a5954354a19381a941 box17503_6_gram638_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x21766194218372a13281a2512130321064a9 box17503_6_gram638_run16_eq (box17503_6_gram638_run24_eq)))

def box17503_6_gram638 : Tree 11 := .close 25 0x21766194218372a13281a2512130321064a961a932a8519882a5954354a19381a94121a0a310a21053a891a851a8a285a081
private theorem box17503_6_gram638_checked : box17503_6_gram638.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram637_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram638_run (by decide +kernel)

private def box17503_6_gram639_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram637_right.bind (run row17503Orientation.signs 8 0x75a1519864a995a871a4954374a154a193817451a94153a891a851a8))).map Grid.toRows)
private def box17503_6_gram639_run0 : Option (Grid 11) := box17503_6_gram639_run0Rows.map Grid.ofRows
private theorem box17503_6_gram639_run0_eq : (box17503_6_gram637_right.bind (run row17503Orientation.signs 8 0x75a1519864a995a871a4954374a154a193817451a94153a891a851a8)) = box17503_6_gram639_run0 := by decide +kernel

private def box17503_6_gram639_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram639_run0.bind (run row17503Orientation.signs 6 0x75a1519864a995a871a49543))).map Grid.toRows)
private def box17503_6_gram639_run8 : Option (Grid 11) := box17503_6_gram639_run8Rows.map Grid.ofRows
private theorem box17503_6_gram639_run8_eq : (box17503_6_gram639_run0.bind (run row17503Orientation.signs 6 0x75a1519864a995a871a49543)) = box17503_6_gram639_run8 := by decide +kernel

private theorem box17503_6_gram639_run : box17503_6_gram637_right.bind (run row17503Orientation.signs 14 0x75a1519864a995a871a4954374a154a193817451a94153a891a851a8) = box17503_6_gram639_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x75a1519864a995a871a4954374a154a193817451a94153a891a851a8 box17503_6_gram639_run0_eq (box17503_6_gram639_run8_eq)

private def box17503_6_gram639_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram639_run8 0 0 1 8 (184904952186484) false).map Grid.toRows)
private def box17503_6_gram639_left : Option (Grid 11) := box17503_6_gram639_leftRows.map Grid.ofRows
private theorem box17503_6_gram639_left_eq : splitChild? row17503Orientation.signs box17503_6_gram639_run8 0 0 1 8 (184904952186484) false = box17503_6_gram639_left := by decide +kernel

private def box17503_6_gram639_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram639_run8 0 0 1 8 (184904952186484) true).map Grid.toRows)
private def box17503_6_gram639_right : Option (Grid 11) := box17503_6_gram639_rightRows.map Grid.ofRows
private theorem box17503_6_gram639_right_eq : splitChild? row17503Orientation.signs box17503_6_gram639_run8 0 0 1 8 (184904952186484) true = box17503_6_gram639_right := by decide +kernel

private def box17503_6_gram640_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram639_left.bind (run row17503Orientation.signs 8 0x312032a921a99276a285824342a1a251725121a032104296927692a1a25172514251a041403121a097a175a154a14381a251a04140315198718387a184a1a38193814381a0818031))).map Grid.toRows)
private def box17503_6_gram640_run0 : Option (Grid 11) := box17503_6_gram640_run0Rows.map Grid.ofRows
private theorem box17503_6_gram640_run0_eq : (box17503_6_gram639_left.bind (run row17503Orientation.signs 8 0x312032a921a99276a285824342a1a251725121a032104296927692a1a25172514251a041403121a097a175a154a14381a251a04140315198718387a184a1a38193814381a0818031)) = box17503_6_gram640_run0 := by decide +kernel

private def box17503_6_gram640_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram640_run0.bind (run row17503Orientation.signs 8 0x312032a921a99276a285824342a1a251725121a032104296927692a1a25172514251a041403121a097a175a154a14381a251a04140315198))).map Grid.toRows)
private def box17503_6_gram640_run8 : Option (Grid 11) := box17503_6_gram640_run8Rows.map Grid.ofRows
private theorem box17503_6_gram640_run8_eq : (box17503_6_gram640_run0.bind (run row17503Orientation.signs 8 0x312032a921a99276a285824342a1a251725121a032104296927692a1a25172514251a041403121a097a175a154a14381a251a04140315198)) = box17503_6_gram640_run8 := by decide +kernel

private def box17503_6_gram640_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram640_run8.bind (run row17503Orientation.signs 8 0x312032a921a99276a285824342a1a251725121a032104296927692a1a25172514251a041403121a0))).map Grid.toRows)
private def box17503_6_gram640_run16 : Option (Grid 11) := box17503_6_gram640_run16Rows.map Grid.ofRows
private theorem box17503_6_gram640_run16_eq : (box17503_6_gram640_run8.bind (run row17503Orientation.signs 8 0x312032a921a99276a285824342a1a251725121a032104296927692a1a25172514251a041403121a0)) = box17503_6_gram640_run16 := by decide +kernel

private def box17503_6_gram640_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram640_run16.bind (run row17503Orientation.signs 8 0x312032a921a99276a285824342a1a251725121a032104296))).map Grid.toRows)
private def box17503_6_gram640_run24 : Option (Grid 11) := box17503_6_gram640_run24Rows.map Grid.ofRows
private theorem box17503_6_gram640_run24_eq : (box17503_6_gram640_run16.bind (run row17503Orientation.signs 8 0x312032a921a99276a285824342a1a251725121a032104296)) = box17503_6_gram640_run24 := by decide +kernel

private def box17503_6_gram640_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram640_run24.bind (run row17503Orientation.signs 4 0x312032a921a99276))).map Grid.toRows)
private def box17503_6_gram640_run32 : Option (Grid 11) := box17503_6_gram640_run32Rows.map Grid.ofRows
private theorem box17503_6_gram640_run32_eq : (box17503_6_gram640_run24.bind (run row17503Orientation.signs 4 0x312032a921a99276)) = box17503_6_gram640_run32 := by decide +kernel

private theorem box17503_6_gram640_run : box17503_6_gram639_left.bind (run row17503Orientation.signs 36 0x312032a921a99276a285824342a1a251725121a032104296927692a1a25172514251a041403121a097a175a154a14381a251a04140315198718387a184a1a38193814381a0818031) = box17503_6_gram640_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x312032a921a99276a285824342a1a251725121a032104296927692a1a25172514251a041403121a097a175a154a14381a251a04140315198718387a184a1a38193814381a0818031 box17503_6_gram640_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x312032a921a99276a285824342a1a251725121a032104296927692a1a25172514251a041403121a097a175a154a14381a251a04140315198 box17503_6_gram640_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x312032a921a99276a285824342a1a251725121a032104296927692a1a25172514251a041403121a0 box17503_6_gram640_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x312032a921a99276a285824342a1a251725121a032104296 box17503_6_gram640_run24_eq (box17503_6_gram640_run32_eq))))

def box17503_6_gram640 : Tree 11 := .close 36 0x312032a921a99276a285824342a1a251725121a032104296927692a1a25172514251a041403121a097a175a154a14381a251a04140315198718387a184a1a38193814381a0818031
private theorem box17503_6_gram640_checked : box17503_6_gram640.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram639_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram640_run (by decide +kernel)

private def box17503_6_gram641_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram639_right.bind (run row17503Orientation.signs 8 0x219882a721a77296927682a5a285824397a192a142a14381a2517251425121a0a210421091a8519887a184a140a1a0818431))).map Grid.toRows)
private def box17503_6_gram641_run0 : Option (Grid 11) := box17503_6_gram641_run0Rows.map Grid.ofRows
private theorem box17503_6_gram641_run0_eq : (box17503_6_gram639_right.bind (run row17503Orientation.signs 8 0x219882a721a77296927682a5a285824397a192a142a14381a2517251425121a0a210421091a8519887a184a140a1a0818431)) = box17503_6_gram641_run0 := by decide +kernel

private def box17503_6_gram641_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram641_run0.bind (run row17503Orientation.signs 8 0x219882a721a77296927682a5a285824397a192a142a14381a2517251425121a0a210))).map Grid.toRows)
private def box17503_6_gram641_run8 : Option (Grid 11) := box17503_6_gram641_run8Rows.map Grid.ofRows
private theorem box17503_6_gram641_run8_eq : (box17503_6_gram641_run0.bind (run row17503Orientation.signs 8 0x219882a721a77296927682a5a285824397a192a142a14381a2517251425121a0a210)) = box17503_6_gram641_run8 := by decide +kernel

private def box17503_6_gram641_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram641_run8.bind (run row17503Orientation.signs 8 0x219882a721a77296927682a5a285824397a1))).map Grid.toRows)
private def box17503_6_gram641_run16 : Option (Grid 11) := box17503_6_gram641_run16Rows.map Grid.ofRows
private theorem box17503_6_gram641_run16_eq : (box17503_6_gram641_run8.bind (run row17503Orientation.signs 8 0x219882a721a77296927682a5a285824397a1)) = box17503_6_gram641_run16 := by decide +kernel

private def box17503_6_gram641_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram641_run16.bind (run row17503Orientation.signs 1 0x2198))).map Grid.toRows)
private def box17503_6_gram641_run24 : Option (Grid 11) := box17503_6_gram641_run24Rows.map Grid.ofRows
private theorem box17503_6_gram641_run24_eq : (box17503_6_gram641_run16.bind (run row17503Orientation.signs 1 0x2198)) = box17503_6_gram641_run24 := by decide +kernel

private theorem box17503_6_gram641_run : box17503_6_gram639_right.bind (run row17503Orientation.signs 25 0x219882a721a77296927682a5a285824397a192a142a14381a2517251425121a0a210421091a8519887a184a140a1a0818431) = box17503_6_gram641_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x219882a721a77296927682a5a285824397a192a142a14381a2517251425121a0a210421091a8519887a184a140a1a0818431 box17503_6_gram641_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x219882a721a77296927682a5a285824397a192a142a14381a2517251425121a0a210 box17503_6_gram641_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x219882a721a77296927682a5a285824397a1 box17503_6_gram641_run16_eq (box17503_6_gram641_run24_eq)))

def box17503_6_gram641 : Tree 11 := .close 25 0x219882a721a77296927682a5a285824397a192a142a14381a2517251425121a0a210421091a8519887a184a140a1a0818431
private theorem box17503_6_gram641_checked : box17503_6_gram641.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram639_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram641_run (by decide +kernel)

def box17503_6_gram639 : Tree 11 := .split 14 0x75a1519864a995a871a4954374a154a193817451a94153a891a851a8 1 8 (184904952186484) box17503_6_gram640 box17503_6_gram641
private theorem box17503_6_gram639_checked : box17503_6_gram639.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram637_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram639_run box17503_6_gram639_left_eq box17503_6_gram639_right_eq box17503_6_gram640_checked box17503_6_gram641_checked

def box17503_6_gram637 : Tree 11 := .split 8 0xa310a041403154a1438151a875a184a1 8 10 (-133628207861628) box17503_6_gram638 box17503_6_gram639
private theorem box17503_6_gram637_checked : box17503_6_gram637.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram636_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram637_run box17503_6_gram637_left_eq box17503_6_gram637_right_eq box17503_6_gram638_checked box17503_6_gram639_checked

private def box17503_6_gram642_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram636_right.bind (run row17503Orientation.signs 8 0x615454a361736153a372637271623281a271726163514351a251725165212130321032a85198619475a1a2512130321064a961a995a853a832a8519882a595a354a193814381a94121a0a310a21053a891a851a891a451a4a081a310))).map Grid.toRows)
private def box17503_6_gram642_run0 : Option (Grid 11) := box17503_6_gram642_run0Rows.map Grid.ofRows
private theorem box17503_6_gram642_run0_eq : (box17503_6_gram636_right.bind (run row17503Orientation.signs 8 0x615454a361736153a372637271623281a271726163514351a251725165212130321032a85198619475a1a2512130321064a961a995a853a832a8519882a595a354a193814381a94121a0a310a21053a891a851a891a451a4a081a310)) = box17503_6_gram642_run0 := by decide +kernel

private def box17503_6_gram642_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram642_run0.bind (run row17503Orientation.signs 8 0x615454a361736153a372637271623281a271726163514351a251725165212130321032a85198619475a1a2512130321064a961a995a853a832a8519882a595a354a193814381a94121a0a310))).map Grid.toRows)
private def box17503_6_gram642_run8 : Option (Grid 11) := box17503_6_gram642_run8Rows.map Grid.ofRows
private theorem box17503_6_gram642_run8_eq : (box17503_6_gram642_run0.bind (run row17503Orientation.signs 8 0x615454a361736153a372637271623281a271726163514351a251725165212130321032a85198619475a1a2512130321064a961a995a853a832a8519882a595a354a193814381a94121a0a310)) = box17503_6_gram642_run8 := by decide +kernel

private def box17503_6_gram642_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram642_run8.bind (run row17503Orientation.signs 8 0x615454a361736153a372637271623281a271726163514351a251725165212130321032a85198619475a1a2512130321064a961a995a853a832a85198))).map Grid.toRows)
private def box17503_6_gram642_run16 : Option (Grid 11) := box17503_6_gram642_run16Rows.map Grid.ofRows
private theorem box17503_6_gram642_run16_eq : (box17503_6_gram642_run8.bind (run row17503Orientation.signs 8 0x615454a361736153a372637271623281a271726163514351a251725165212130321032a85198619475a1a2512130321064a961a995a853a832a85198)) = box17503_6_gram642_run16 := by decide +kernel

private def box17503_6_gram642_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram642_run16.bind (run row17503Orientation.signs 8 0x615454a361736153a372637271623281a271726163514351a251725165212130321032a85198619475a1a251))).map Grid.toRows)
private def box17503_6_gram642_run24 : Option (Grid 11) := box17503_6_gram642_run24Rows.map Grid.ofRows
private theorem box17503_6_gram642_run24_eq : (box17503_6_gram642_run16.bind (run row17503Orientation.signs 8 0x615454a361736153a372637271623281a271726163514351a251725165212130321032a85198619475a1a251)) = box17503_6_gram642_run24 := by decide +kernel

private def box17503_6_gram642_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram642_run24.bind (run row17503Orientation.signs 8 0x615454a361736153a372637271623281a271726163514351a2517251))).map Grid.toRows)
private def box17503_6_gram642_run32 : Option (Grid 11) := box17503_6_gram642_run32Rows.map Grid.ofRows
private theorem box17503_6_gram642_run32_eq : (box17503_6_gram642_run24.bind (run row17503Orientation.signs 8 0x615454a361736153a372637271623281a271726163514351a2517251)) = box17503_6_gram642_run32 := by decide +kernel

private def box17503_6_gram642_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram642_run32.bind (run row17503Orientation.signs 6 0x615454a361736153a3726372))).map Grid.toRows)
private def box17503_6_gram642_run40 : Option (Grid 11) := box17503_6_gram642_run40Rows.map Grid.ofRows
private theorem box17503_6_gram642_run40_eq : (box17503_6_gram642_run32.bind (run row17503Orientation.signs 6 0x615454a361736153a3726372)) = box17503_6_gram642_run40 := by decide +kernel

private theorem box17503_6_gram642_run : box17503_6_gram636_right.bind (run row17503Orientation.signs 46 0x615454a361736153a372637271623281a271726163514351a251725165212130321032a85198619475a1a2512130321064a961a995a853a832a8519882a595a354a193814381a94121a0a310a21053a891a851a891a451a4a081a310) = box17503_6_gram642_run40 :=
  run_from_eq row17503Orientation.signs 8 38 0x615454a361736153a372637271623281a271726163514351a251725165212130321032a85198619475a1a2512130321064a961a995a853a832a8519882a595a354a193814381a94121a0a310a21053a891a851a891a451a4a081a310 box17503_6_gram642_run0_eq (run_from_eq row17503Orientation.signs 8 30 0x615454a361736153a372637271623281a271726163514351a251725165212130321032a85198619475a1a2512130321064a961a995a853a832a8519882a595a354a193814381a94121a0a310 box17503_6_gram642_run8_eq (run_from_eq row17503Orientation.signs 8 22 0x615454a361736153a372637271623281a271726163514351a251725165212130321032a85198619475a1a2512130321064a961a995a853a832a85198 box17503_6_gram642_run16_eq (run_from_eq row17503Orientation.signs 8 14 0x615454a361736153a372637271623281a271726163514351a251725165212130321032a85198619475a1a251 box17503_6_gram642_run24_eq (run_from_eq row17503Orientation.signs 8 6 0x615454a361736153a372637271623281a271726163514351a2517251 box17503_6_gram642_run32_eq (box17503_6_gram642_run40_eq)))))

def box17503_6_gram642 : Tree 11 := .close 46 0x615454a361736153a372637271623281a271726163514351a251725165212130321032a85198619475a1a2512130321064a961a995a853a832a8519882a595a354a193814381a94121a0a310a21053a891a851a891a451a4a081a310
private theorem box17503_6_gram642_checked : box17503_6_gram642.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram636_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram642_run (by decide +kernel)

def box17503_6_gram636 : Tree 11 := .split 4 0x75a851a8a0818431 1 10 (108188775249349) box17503_6_gram637 box17503_6_gram642
private theorem box17503_6_gram636_checked : box17503_6_gram636.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram618_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram636_run box17503_6_gram636_left_eq box17503_6_gram636_right_eq box17503_6_gram637_checked box17503_6_gram642_checked

def box17503_6_gram618 : Tree 11 := .split 1 0xa285 1 8 (172583114980650) box17503_6_gram619 box17503_6_gram636
theorem box17503_6_gram618_checked : box17503_6_gram618.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram617_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram618_run box17503_6_gram618_left_eq box17503_6_gram618_right_eq box17503_6_gram619_checked box17503_6_gram636_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
