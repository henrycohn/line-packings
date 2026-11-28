module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box14.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box14.Bounds

/-! # Gram checks for row 17503 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_14_gram2318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2290_right.bind (run row17503Orientation.signs 8 0x93a853a8519851a44381a941a31091a891a484a1a08184318031))).map Grid.toRows)
private def box17503_14_gram2318_run0 : Option (Grid 11) := box17503_14_gram2318_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2318_run0_eq : (box17503_14_gram2290_right.bind (run row17503Orientation.signs 8 0x93a853a8519851a44381a941a31091a891a484a1a08184318031)) = box17503_14_gram2318_run0 := by decide +kernel

private def box17503_14_gram2318_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2318_run0.bind (run row17503Orientation.signs 5 0x93a853a8519851a44381))).map Grid.toRows)
private def box17503_14_gram2318_run8 : Option (Grid 11) := box17503_14_gram2318_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2318_run8_eq : (box17503_14_gram2318_run0.bind (run row17503Orientation.signs 5 0x93a853a8519851a44381)) = box17503_14_gram2318_run8 := by decide +kernel

private theorem box17503_14_gram2318_run : box17503_14_gram2290_right.bind (run row17503Orientation.signs 13 0x93a853a8519851a44381a941a31091a891a484a1a08184318031) = box17503_14_gram2318_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x93a853a8519851a44381a941a31091a891a484a1a08184318031 box17503_14_gram2318_run0_eq (box17503_14_gram2318_run8_eq)

private def box17503_14_gram2318_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2318_run8 0 0 1 10 (163680793849423) false).map Grid.toRows)
private def box17503_14_gram2318_left : Option (Grid 11) := box17503_14_gram2318_leftRows.map Grid.ofRows
private theorem box17503_14_gram2318_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2318_run8 0 0 1 10 (163680793849423) false = box17503_14_gram2318_left := by decide +kernel

private def box17503_14_gram2318_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2318_run8 0 0 1 10 (163680793849423) true).map Grid.toRows)
private def box17503_14_gram2318_right : Option (Grid 11) := box17503_14_gram2318_rightRows.map Grid.ofRows
private theorem box17503_14_gram2318_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2318_run8 0 0 1 10 (163680793849423) true = box17503_14_gram2318_right := by decide +kernel

private def box17503_14_gram2319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2318_left.bind (run row17503Orientation.signs 6 0x91a451a4954354a1a941a031))).map Grid.toRows)
private def box17503_14_gram2319_run0 : Option (Grid 11) := box17503_14_gram2319_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2319_run0_eq : (box17503_14_gram2318_left.bind (run row17503Orientation.signs 6 0x91a451a4954354a1a941a031)) = box17503_14_gram2319_run0 := by decide +kernel

private theorem box17503_14_gram2319_run : box17503_14_gram2318_left.bind (run row17503Orientation.signs 6 0x91a451a4954354a1a941a031) = box17503_14_gram2319_run0 :=
  box17503_14_gram2319_run0_eq

private def box17503_14_gram2319_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2319_run0 0 0 8 10 (-65054350993799) false).map Grid.toRows)
private def box17503_14_gram2319_left : Option (Grid 11) := box17503_14_gram2319_leftRows.map Grid.ofRows
private theorem box17503_14_gram2319_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2319_run0 0 0 8 10 (-65054350993799) false = box17503_14_gram2319_left := by decide +kernel

private def box17503_14_gram2319_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2319_run0 0 0 8 10 (-65054350993799) true).map Grid.toRows)
private def box17503_14_gram2319_right : Option (Grid 11) := box17503_14_gram2319_rightRows.map Grid.ofRows
private theorem box17503_14_gram2319_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2319_run0 0 0 8 10 (-65054350993799) true = box17503_14_gram2319_right := by decide +kernel

private def box17503_14_gram2320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2319_left.bind (run row17503Orientation.signs 8 0x312032a92194429392434351a25142512130321093a832a85198429682a5829592a354a1a251a9412150321064a995a893a853a8519891a451a454a1a9412150a31091a851a850a850a1a081))).map Grid.toRows)
private def box17503_14_gram2320_run0 : Option (Grid 11) := box17503_14_gram2320_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2320_run0_eq : (box17503_14_gram2319_left.bind (run row17503Orientation.signs 8 0x312032a92194429392434351a25142512130321093a832a85198429682a5829592a354a1a251a9412150321064a995a893a853a8519891a451a454a1a9412150a31091a851a850a850a1a081)) = box17503_14_gram2320_run0 := by decide +kernel

private def box17503_14_gram2320_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2320_run0.bind (run row17503Orientation.signs 8 0x312032a92194429392434351a25142512130321093a832a85198429682a5829592a354a1a251a9412150321064a995a893a853a8519891a451a454a1))).map Grid.toRows)
private def box17503_14_gram2320_run8 : Option (Grid 11) := box17503_14_gram2320_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2320_run8_eq : (box17503_14_gram2320_run0.bind (run row17503Orientation.signs 8 0x312032a92194429392434351a25142512130321093a832a85198429682a5829592a354a1a251a9412150321064a995a893a853a8519891a451a454a1)) = box17503_14_gram2320_run8 := by decide +kernel

private def box17503_14_gram2320_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2320_run8.bind (run row17503Orientation.signs 8 0x312032a92194429392434351a25142512130321093a832a85198429682a5829592a354a1a251a94121503210))).map Grid.toRows)
private def box17503_14_gram2320_run16 : Option (Grid 11) := box17503_14_gram2320_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2320_run16_eq : (box17503_14_gram2320_run8.bind (run row17503Orientation.signs 8 0x312032a92194429392434351a25142512130321093a832a85198429682a5829592a354a1a251a94121503210)) = box17503_14_gram2320_run16 := by decide +kernel

private def box17503_14_gram2320_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2320_run16.bind (run row17503Orientation.signs 8 0x312032a92194429392434351a25142512130321093a832a851984296))).map Grid.toRows)
private def box17503_14_gram2320_run24 : Option (Grid 11) := box17503_14_gram2320_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2320_run24_eq : (box17503_14_gram2320_run16.bind (run row17503Orientation.signs 8 0x312032a92194429392434351a25142512130321093a832a851984296)) = box17503_14_gram2320_run24 := by decide +kernel

private def box17503_14_gram2320_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2320_run24.bind (run row17503Orientation.signs 6 0x312032a92194429392434351))).map Grid.toRows)
private def box17503_14_gram2320_run32 : Option (Grid 11) := box17503_14_gram2320_run32Rows.map Grid.ofRows
private theorem box17503_14_gram2320_run32_eq : (box17503_14_gram2320_run24.bind (run row17503Orientation.signs 6 0x312032a92194429392434351)) = box17503_14_gram2320_run32 := by decide +kernel

private theorem box17503_14_gram2320_run : box17503_14_gram2319_left.bind (run row17503Orientation.signs 38 0x312032a92194429392434351a25142512130321093a832a85198429682a5829592a354a1a251a9412150321064a995a893a853a8519891a451a454a1a9412150a31091a851a850a850a1a081) = box17503_14_gram2320_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x312032a92194429392434351a25142512130321093a832a85198429682a5829592a354a1a251a9412150321064a995a893a853a8519891a451a454a1a9412150a31091a851a850a850a1a081 box17503_14_gram2320_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x312032a92194429392434351a25142512130321093a832a85198429682a5829592a354a1a251a9412150321064a995a893a853a8519891a451a454a1 box17503_14_gram2320_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x312032a92194429392434351a25142512130321093a832a85198429682a5829592a354a1a251a94121503210 box17503_14_gram2320_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x312032a92194429392434351a25142512130321093a832a851984296 box17503_14_gram2320_run24_eq (box17503_14_gram2320_run32_eq))))

def box17503_14_gram2320 : Tree 11 := .close 38 0x312032a92194429392434351a25142512130321093a832a85198429682a5829592a354a1a251a9412150321064a995a893a853a8519891a451a454a1a9412150a31091a851a850a850a1a081
private theorem box17503_14_gram2320_checked : box17503_14_gram2320.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2319_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2320_run (by decide +kernel)

private def box17503_14_gram2321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2319_right.bind (run row17503Orientation.signs 2 0x503161a8))).map Grid.toRows)
private def box17503_14_gram2321_run0 : Option (Grid 11) := box17503_14_gram2321_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2321_run0_eq : (box17503_14_gram2319_right.bind (run row17503Orientation.signs 2 0x503161a8)) = box17503_14_gram2321_run0 := by decide +kernel

private theorem box17503_14_gram2321_run : box17503_14_gram2319_right.bind (run row17503Orientation.signs 2 0x503161a8) = box17503_14_gram2321_run0 :=
  box17503_14_gram2321_run0_eq

private def box17503_14_gram2321_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2321_run0 0 0 1 8 (188687280159868) false).map Grid.toRows)
private def box17503_14_gram2321_left : Option (Grid 11) := box17503_14_gram2321_leftRows.map Grid.ofRows
private theorem box17503_14_gram2321_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2321_run0 0 0 1 8 (188687280159868) false = box17503_14_gram2321_left := by decide +kernel

private def box17503_14_gram2321_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2321_run0 0 0 1 8 (188687280159868) true).map Grid.toRows)
private def box17503_14_gram2321_right : Option (Grid 11) := box17503_14_gram2321_rightRows.map Grid.ofRows
private theorem box17503_14_gram2321_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2321_run0 0 0 1 8 (188687280159868) true = box17503_14_gram2321_right := by decide +kernel

private def box17503_14_gram2322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2321_left.bind (run row17503Orientation.signs 8 0xa28582959285619464a995a8a9436571435193a882a5215051a4a94375a154a14351a2515031215053a851a850a8a381a0818031))).map Grid.toRows)
private def box17503_14_gram2322_run0 : Option (Grid 11) := box17503_14_gram2322_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2322_run0_eq : (box17503_14_gram2321_left.bind (run row17503Orientation.signs 8 0xa28582959285619464a995a8a9436571435193a882a5215051a4a94375a154a14351a2515031215053a851a850a8a381a0818031)) = box17503_14_gram2322_run0 := by decide +kernel

private def box17503_14_gram2322_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2322_run0.bind (run row17503Orientation.signs 8 0xa28582959285619464a995a8a9436571435193a882a5215051a4a94375a154a14351a251))).map Grid.toRows)
private def box17503_14_gram2322_run8 : Option (Grid 11) := box17503_14_gram2322_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2322_run8_eq : (box17503_14_gram2322_run0.bind (run row17503Orientation.signs 8 0xa28582959285619464a995a8a9436571435193a882a5215051a4a94375a154a14351a251)) = box17503_14_gram2322_run8 := by decide +kernel

private def box17503_14_gram2322_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2322_run8.bind (run row17503Orientation.signs 8 0xa28582959285619464a995a8a9436571435193a8))).map Grid.toRows)
private def box17503_14_gram2322_run16 : Option (Grid 11) := box17503_14_gram2322_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2322_run16_eq : (box17503_14_gram2322_run8.bind (run row17503Orientation.signs 8 0xa28582959285619464a995a8a9436571435193a8)) = box17503_14_gram2322_run16 := by decide +kernel

private def box17503_14_gram2322_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2322_run16.bind (run row17503Orientation.signs 2 0xa2858295))).map Grid.toRows)
private def box17503_14_gram2322_run24 : Option (Grid 11) := box17503_14_gram2322_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2322_run24_eq : (box17503_14_gram2322_run16.bind (run row17503Orientation.signs 2 0xa2858295)) = box17503_14_gram2322_run24 := by decide +kernel

private theorem box17503_14_gram2322_run : box17503_14_gram2321_left.bind (run row17503Orientation.signs 26 0xa28582959285619464a995a8a9436571435193a882a5215051a4a94375a154a14351a2515031215053a851a850a8a381a0818031) = box17503_14_gram2322_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0xa28582959285619464a995a8a9436571435193a882a5215051a4a94375a154a14351a2515031215053a851a850a8a381a0818031 box17503_14_gram2322_run0_eq (run_from_eq row17503Orientation.signs 8 10 0xa28582959285619464a995a8a9436571435193a882a5215051a4a94375a154a14351a251 box17503_14_gram2322_run8_eq (run_from_eq row17503Orientation.signs 8 2 0xa28582959285619464a995a8a9436571435193a8 box17503_14_gram2322_run16_eq (box17503_14_gram2322_run24_eq)))

private def box17503_14_gram2322_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2322_run24 0 0 1 10 (157516641170946) false).map Grid.toRows)
private def box17503_14_gram2322_left : Option (Grid 11) := box17503_14_gram2322_leftRows.map Grid.ofRows
private theorem box17503_14_gram2322_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2322_run24 0 0 1 10 (157516641170946) false = box17503_14_gram2322_left := by decide +kernel

private def box17503_14_gram2322_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2322_run24 0 0 1 10 (157516641170946) true).map Grid.toRows)
private def box17503_14_gram2322_right : Option (Grid 11) := box17503_14_gram2322_rightRows.map Grid.ofRows
private theorem box17503_14_gram2322_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2322_run24 0 0 1 10 (157516641170946) true = box17503_14_gram2322_right := by decide +kernel

private def box17503_14_gram2323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2322_left.bind (run row17503Orientation.signs 8 0x9052504292a1a2514251a241903191802130321032a993a850984296a943905292a143816451a251903165212130321095a893a832a884a582a5829591a46194a94354a143816571a251503121a064a995a893a892a884a591a451a4a94375a154a14351a25121a093a853a851a884a154a140a1a381a251a941a031))).map Grid.toRows)
private def box17503_14_gram2323_run0 : Option (Grid 11) := box17503_14_gram2323_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2323_run0_eq : (box17503_14_gram2322_left.bind (run row17503Orientation.signs 8 0x9052504292a1a2514251a241903191802130321032a993a850984296a943905292a143816451a251903165212130321095a893a832a884a582a5829591a46194a94354a143816571a251503121a064a995a893a892a884a591a451a4a94375a154a14351a25121a093a853a851a884a154a140a1a381a251a941a031)) = box17503_14_gram2323_run0 := by decide +kernel

private def box17503_14_gram2323_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2323_run0.bind (run row17503Orientation.signs 8 0x9052504292a1a2514251a241903191802130321032a993a850984296a943905292a143816451a251903165212130321095a893a832a884a582a5829591a46194a94354a143816571a251503121a064a995a893a892a884a591a451a4a94375a154a14351a25121a093a853a8))).map Grid.toRows)
private def box17503_14_gram2323_run8 : Option (Grid 11) := box17503_14_gram2323_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2323_run8_eq : (box17503_14_gram2323_run0.bind (run row17503Orientation.signs 8 0x9052504292a1a2514251a241903191802130321032a993a850984296a943905292a143816451a251903165212130321095a893a832a884a582a5829591a46194a94354a143816571a251503121a064a995a893a892a884a591a451a4a94375a154a14351a25121a093a853a8)) = box17503_14_gram2323_run8 := by decide +kernel

private def box17503_14_gram2323_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2323_run8.bind (run row17503Orientation.signs 8 0x9052504292a1a2514251a241903191802130321032a993a850984296a943905292a143816451a251903165212130321095a893a832a884a582a5829591a46194a94354a143816571a251503121a064a995a893a892a884a591a451a4))).map Grid.toRows)
private def box17503_14_gram2323_run16 : Option (Grid 11) := box17503_14_gram2323_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2323_run16_eq : (box17503_14_gram2323_run8.bind (run row17503Orientation.signs 8 0x9052504292a1a2514251a241903191802130321032a993a850984296a943905292a143816451a251903165212130321095a893a832a884a582a5829591a46194a94354a143816571a251503121a064a995a893a892a884a591a451a4)) = box17503_14_gram2323_run16 := by decide +kernel

private def box17503_14_gram2323_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2323_run16.bind (run row17503Orientation.signs 8 0x9052504292a1a2514251a241903191802130321032a993a850984296a943905292a143816451a251903165212130321095a893a832a884a582a5829591a46194a94354a143816571a2515031))).map Grid.toRows)
private def box17503_14_gram2323_run24 : Option (Grid 11) := box17503_14_gram2323_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2323_run24_eq : (box17503_14_gram2323_run16.bind (run row17503Orientation.signs 8 0x9052504292a1a2514251a241903191802130321032a993a850984296a943905292a143816451a251903165212130321095a893a832a884a582a5829591a46194a94354a143816571a2515031)) = box17503_14_gram2323_run24 := by decide +kernel

private def box17503_14_gram2323_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2323_run24.bind (run row17503Orientation.signs 8 0x9052504292a1a2514251a241903191802130321032a993a850984296a943905292a143816451a251903165212130321095a893a832a884a582a58295))).map Grid.toRows)
private def box17503_14_gram2323_run32 : Option (Grid 11) := box17503_14_gram2323_run32Rows.map Grid.ofRows
private theorem box17503_14_gram2323_run32_eq : (box17503_14_gram2323_run24.bind (run row17503Orientation.signs 8 0x9052504292a1a2514251a241903191802130321032a993a850984296a943905292a143816451a251903165212130321095a893a832a884a582a58295)) = box17503_14_gram2323_run32 := by decide +kernel

private def box17503_14_gram2323_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2323_run32.bind (run row17503Orientation.signs 8 0x9052504292a1a2514251a241903191802130321032a993a850984296a943905292a143816451a25190316521))).map Grid.toRows)
private def box17503_14_gram2323_run40 : Option (Grid 11) := box17503_14_gram2323_run40Rows.map Grid.ofRows
private theorem box17503_14_gram2323_run40_eq : (box17503_14_gram2323_run32.bind (run row17503Orientation.signs 8 0x9052504292a1a2514251a241903191802130321032a993a850984296a943905292a143816451a25190316521)) = box17503_14_gram2323_run40 := by decide +kernel

private def box17503_14_gram2323_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2323_run40.bind (run row17503Orientation.signs 8 0x9052504292a1a2514251a241903191802130321032a993a850984296))).map Grid.toRows)
private def box17503_14_gram2323_run48 : Option (Grid 11) := box17503_14_gram2323_run48Rows.map Grid.ofRows
private theorem box17503_14_gram2323_run48_eq : (box17503_14_gram2323_run40.bind (run row17503Orientation.signs 8 0x9052504292a1a2514251a241903191802130321032a993a850984296)) = box17503_14_gram2323_run48 := by decide +kernel

private def box17503_14_gram2323_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2323_run48.bind (run row17503Orientation.signs 6 0x9052504292a1a2514251a241))).map Grid.toRows)
private def box17503_14_gram2323_run56 : Option (Grid 11) := box17503_14_gram2323_run56Rows.map Grid.ofRows
private theorem box17503_14_gram2323_run56_eq : (box17503_14_gram2323_run48.bind (run row17503Orientation.signs 6 0x9052504292a1a2514251a241)) = box17503_14_gram2323_run56 := by decide +kernel

private theorem box17503_14_gram2323_run : box17503_14_gram2322_left.bind (run row17503Orientation.signs 62 0x9052504292a1a2514251a241903191802130321032a993a850984296a943905292a143816451a251903165212130321095a893a832a884a582a5829591a46194a94354a143816571a251503121a064a995a893a892a884a591a451a4a94375a154a14351a25121a093a853a851a884a154a140a1a381a251a941a031) = box17503_14_gram2323_run56 :=
  run_from_eq row17503Orientation.signs 8 54 0x9052504292a1a2514251a241903191802130321032a993a850984296a943905292a143816451a251903165212130321095a893a832a884a582a5829591a46194a94354a143816571a251503121a064a995a893a892a884a591a451a4a94375a154a14351a25121a093a853a851a884a154a140a1a381a251a941a031 box17503_14_gram2323_run0_eq (run_from_eq row17503Orientation.signs 8 46 0x9052504292a1a2514251a241903191802130321032a993a850984296a943905292a143816451a251903165212130321095a893a832a884a582a5829591a46194a94354a143816571a251503121a064a995a893a892a884a591a451a4a94375a154a14351a25121a093a853a8 box17503_14_gram2323_run8_eq (run_from_eq row17503Orientation.signs 8 38 0x9052504292a1a2514251a241903191802130321032a993a850984296a943905292a143816451a251903165212130321095a893a832a884a582a5829591a46194a94354a143816571a251503121a064a995a893a892a884a591a451a4 box17503_14_gram2323_run16_eq (run_from_eq row17503Orientation.signs 8 30 0x9052504292a1a2514251a241903191802130321032a993a850984296a943905292a143816451a251903165212130321095a893a832a884a582a5829591a46194a94354a143816571a2515031 box17503_14_gram2323_run24_eq (run_from_eq row17503Orientation.signs 8 22 0x9052504292a1a2514251a241903191802130321032a993a850984296a943905292a143816451a251903165212130321095a893a832a884a582a58295 box17503_14_gram2323_run32_eq (run_from_eq row17503Orientation.signs 8 14 0x9052504292a1a2514251a241903191802130321032a993a850984296a943905292a143816451a25190316521 box17503_14_gram2323_run40_eq (run_from_eq row17503Orientation.signs 8 6 0x9052504292a1a2514251a241903191802130321032a993a850984296 box17503_14_gram2323_run48_eq (box17503_14_gram2323_run56_eq)))))))

def box17503_14_gram2323 : Tree 11 := .close 62 0x9052504292a1a2514251a241903191802130321032a993a850984296a943905292a143816451a251903165212130321095a893a832a884a582a5829591a46194a94354a143816571a251503121a064a995a893a892a884a591a451a4a94375a154a14351a25121a093a853a851a884a154a140a1a381a251a941a031
private theorem box17503_14_gram2323_checked : box17503_14_gram2323.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2322_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2323_run (by decide +kernel)

private def box17503_14_gram2324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2322_right.bind (run row17503Orientation.signs 8 0x609260829052605292a1a2518251605190315031652150212130321086a982a932a993a8659886a7a697829591a451a46194608492a3a94354a1845164514351a25121a097a895a893a853a891a861a851a886a791a451a487a3a94387a184a154a140a1a381a081a251a031))).map Grid.toRows)
private def box17503_14_gram2324_run0 : Option (Grid 11) := box17503_14_gram2324_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2324_run0_eq : (box17503_14_gram2322_right.bind (run row17503Orientation.signs 8 0x609260829052605292a1a2518251605190315031652150212130321086a982a932a993a8659886a7a697829591a451a46194608492a3a94354a1845164514351a25121a097a895a893a853a891a861a851a886a791a451a487a3a94387a184a154a140a1a381a081a251a031)) = box17503_14_gram2324_run0 := by decide +kernel

private def box17503_14_gram2324_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2324_run0.bind (run row17503Orientation.signs 8 0x609260829052605292a1a2518251605190315031652150212130321086a982a932a993a8659886a7a697829591a451a46194608492a3a94354a1845164514351a25121a097a895a893a853a891a861a851a886a791a451a487a3a943))).map Grid.toRows)
private def box17503_14_gram2324_run8 : Option (Grid 11) := box17503_14_gram2324_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2324_run8_eq : (box17503_14_gram2324_run0.bind (run row17503Orientation.signs 8 0x609260829052605292a1a2518251605190315031652150212130321086a982a932a993a8659886a7a697829591a451a46194608492a3a94354a1845164514351a25121a097a895a893a853a891a861a851a886a791a451a487a3a943)) = box17503_14_gram2324_run8 := by decide +kernel

private def box17503_14_gram2324_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2324_run8.bind (run row17503Orientation.signs 8 0x609260829052605292a1a2518251605190315031652150212130321086a982a932a993a8659886a7a697829591a451a46194608492a3a94354a1845164514351a25121a097a895a893a853a8))).map Grid.toRows)
private def box17503_14_gram2324_run16 : Option (Grid 11) := box17503_14_gram2324_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2324_run16_eq : (box17503_14_gram2324_run8.bind (run row17503Orientation.signs 8 0x609260829052605292a1a2518251605190315031652150212130321086a982a932a993a8659886a7a697829591a451a46194608492a3a94354a1845164514351a25121a097a895a893a853a8)) = box17503_14_gram2324_run16 := by decide +kernel

private def box17503_14_gram2324_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2324_run16.bind (run row17503Orientation.signs 8 0x609260829052605292a1a2518251605190315031652150212130321086a982a932a993a8659886a7a697829591a451a46194608492a3a94354a18451))).map Grid.toRows)
private def box17503_14_gram2324_run24 : Option (Grid 11) := box17503_14_gram2324_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2324_run24_eq : (box17503_14_gram2324_run16.bind (run row17503Orientation.signs 8 0x609260829052605292a1a2518251605190315031652150212130321086a982a932a993a8659886a7a697829591a451a46194608492a3a94354a18451)) = box17503_14_gram2324_run24 := by decide +kernel

private def box17503_14_gram2324_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2324_run24.bind (run row17503Orientation.signs 8 0x609260829052605292a1a2518251605190315031652150212130321086a982a932a993a8659886a7a6978295))).map Grid.toRows)
private def box17503_14_gram2324_run32 : Option (Grid 11) := box17503_14_gram2324_run32Rows.map Grid.ofRows
private theorem box17503_14_gram2324_run32_eq : (box17503_14_gram2324_run24.bind (run row17503Orientation.signs 8 0x609260829052605292a1a2518251605190315031652150212130321086a982a932a993a8659886a7a6978295)) = box17503_14_gram2324_run32 := by decide +kernel

private def box17503_14_gram2324_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2324_run32.bind (run row17503Orientation.signs 8 0x609260829052605292a1a25182516051903150316521502121303210))).map Grid.toRows)
private def box17503_14_gram2324_run40 : Option (Grid 11) := box17503_14_gram2324_run40Rows.map Grid.ofRows
private theorem box17503_14_gram2324_run40_eq : (box17503_14_gram2324_run32.bind (run row17503Orientation.signs 8 0x609260829052605292a1a25182516051903150316521502121303210)) = box17503_14_gram2324_run40 := by decide +kernel

private def box17503_14_gram2324_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2324_run40.bind (run row17503Orientation.signs 6 0x609260829052605292a1a251))).map Grid.toRows)
private def box17503_14_gram2324_run48 : Option (Grid 11) := box17503_14_gram2324_run48Rows.map Grid.ofRows
private theorem box17503_14_gram2324_run48_eq : (box17503_14_gram2324_run40.bind (run row17503Orientation.signs 6 0x609260829052605292a1a251)) = box17503_14_gram2324_run48 := by decide +kernel

private theorem box17503_14_gram2324_run : box17503_14_gram2322_right.bind (run row17503Orientation.signs 54 0x609260829052605292a1a2518251605190315031652150212130321086a982a932a993a8659886a7a697829591a451a46194608492a3a94354a1845164514351a25121a097a895a893a853a891a861a851a886a791a451a487a3a94387a184a154a140a1a381a081a251a031) = box17503_14_gram2324_run48 :=
  run_from_eq row17503Orientation.signs 8 46 0x609260829052605292a1a2518251605190315031652150212130321086a982a932a993a8659886a7a697829591a451a46194608492a3a94354a1845164514351a25121a097a895a893a853a891a861a851a886a791a451a487a3a94387a184a154a140a1a381a081a251a031 box17503_14_gram2324_run0_eq (run_from_eq row17503Orientation.signs 8 38 0x609260829052605292a1a2518251605190315031652150212130321086a982a932a993a8659886a7a697829591a451a46194608492a3a94354a1845164514351a25121a097a895a893a853a891a861a851a886a791a451a487a3a943 box17503_14_gram2324_run8_eq (run_from_eq row17503Orientation.signs 8 30 0x609260829052605292a1a2518251605190315031652150212130321086a982a932a993a8659886a7a697829591a451a46194608492a3a94354a1845164514351a25121a097a895a893a853a8 box17503_14_gram2324_run16_eq (run_from_eq row17503Orientation.signs 8 22 0x609260829052605292a1a2518251605190315031652150212130321086a982a932a993a8659886a7a697829591a451a46194608492a3a94354a18451 box17503_14_gram2324_run24_eq (run_from_eq row17503Orientation.signs 8 14 0x609260829052605292a1a2518251605190315031652150212130321086a982a932a993a8659886a7a6978295 box17503_14_gram2324_run32_eq (run_from_eq row17503Orientation.signs 8 6 0x609260829052605292a1a25182516051903150316521502121303210 box17503_14_gram2324_run40_eq (box17503_14_gram2324_run48_eq))))))

def box17503_14_gram2324 : Tree 11 := .close 54 0x609260829052605292a1a2518251605190315031652150212130321086a982a932a993a8659886a7a697829591a451a46194608492a3a94354a1845164514351a25121a097a895a893a853a891a861a851a886a791a451a487a3a94387a184a154a140a1a381a081a251a031
private theorem box17503_14_gram2324_checked : box17503_14_gram2324.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2322_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2324_run (by decide +kernel)

def box17503_14_gram2322 : Tree 11 := .split 26 0xa28582959285619464a995a8a9436571435193a882a5215051a4a94375a154a14351a2515031215053a851a850a8a381a0818031 1 10 (157516641170946) box17503_14_gram2323 box17503_14_gram2324
private theorem box17503_14_gram2322_checked : box17503_14_gram2322.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2321_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2322_run box17503_14_gram2322_left_eq box17503_14_gram2322_right_eq box17503_14_gram2323_checked box17503_14_gram2324_checked

private def box17503_14_gram2325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2321_right.bind (run row17503Orientation.signs 1 0xa581))).map Grid.toRows)
private def box17503_14_gram2325_run0 : Option (Grid 11) := box17503_14_gram2325_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2325_run0_eq : (box17503_14_gram2321_right.bind (run row17503Orientation.signs 1 0xa581)) = box17503_14_gram2325_run0 := by decide +kernel

private theorem box17503_14_gram2325_run : box17503_14_gram2321_right.bind (run row17503Orientation.signs 1 0xa581) = box17503_14_gram2325_run0 :=
  box17503_14_gram2325_run0_eq

def box17503_14_gram2325 : Tree 11 := .close 1 0xa581
private theorem box17503_14_gram2325_checked : box17503_14_gram2325.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2321_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2325_run (by decide +kernel)

def box17503_14_gram2321 : Tree 11 := .split 2 0x503161a8 1 8 (188687280159868) box17503_14_gram2322 box17503_14_gram2325
private theorem box17503_14_gram2321_checked : box17503_14_gram2321.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2319_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2321_run box17503_14_gram2321_left_eq box17503_14_gram2321_right_eq box17503_14_gram2322_checked box17503_14_gram2325_checked

def box17503_14_gram2319 : Tree 11 := .split 6 0x91a451a4954354a1a941a031 8 10 (-65054350993799) box17503_14_gram2320 box17503_14_gram2321
private theorem box17503_14_gram2319_checked : box17503_14_gram2319.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2318_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2319_run box17503_14_gram2319_left_eq box17503_14_gram2319_right_eq box17503_14_gram2320_checked box17503_14_gram2321_checked

private def box17503_14_gram2326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2318_right.bind (run row17503Orientation.signs 5 0xa58151a454a151a454a1))).map Grid.toRows)
private def box17503_14_gram2326_run0 : Option (Grid 11) := box17503_14_gram2326_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2326_run0_eq : (box17503_14_gram2318_right.bind (run row17503Orientation.signs 5 0xa58151a454a151a454a1)) = box17503_14_gram2326_run0 := by decide +kernel

private theorem box17503_14_gram2326_run : box17503_14_gram2318_right.bind (run row17503Orientation.signs 5 0xa58151a454a151a454a1) = box17503_14_gram2326_run0 :=
  box17503_14_gram2326_run0_eq

def box17503_14_gram2326 : Tree 11 := .close 5 0xa58151a454a151a454a1
private theorem box17503_14_gram2326_checked : box17503_14_gram2326.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2318_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2326_run (by decide +kernel)

def box17503_14_gram2318 : Tree 11 := .split 13 0x93a853a8519851a44381a941a31091a891a484a1a08184318031 1 10 (163680793849423) box17503_14_gram2319 box17503_14_gram2326
theorem box17503_14_gram2318_checked : box17503_14_gram2318.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2290_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2318_run box17503_14_gram2318_left_eq box17503_14_gram2318_right_eq box17503_14_gram2319_checked box17503_14_gram2326_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
