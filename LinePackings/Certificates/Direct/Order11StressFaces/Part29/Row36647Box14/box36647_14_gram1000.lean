module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box14.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box14.Bounds

/-! # Gram checks for row 36647 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_14_gram1000_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram999_left.bind (run row36647Orientation.signs 1 0xa265))).map Grid.toRows)
private def box36647_14_gram1000_run0 : Option (Grid 11) := box36647_14_gram1000_run0Rows.map Grid.ofRows
private theorem box36647_14_gram1000_run0_eq : (box36647_14_gram999_left.bind (run row36647Orientation.signs 1 0xa265)) = box36647_14_gram1000_run0 := by decide +kernel

private theorem box36647_14_gram1000_run : box36647_14_gram999_left.bind (run row36647Orientation.signs 1 0xa265) = box36647_14_gram1000_run0 :=
  box36647_14_gram1000_run0_eq

private def box36647_14_gram1000_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1000_run0 0 0 4 5 (139024183135517) false).map Grid.toRows)
private def box36647_14_gram1000_left : Option (Grid 11) := box36647_14_gram1000_leftRows.map Grid.ofRows
private theorem box36647_14_gram1000_left_eq : splitChild? row36647Orientation.signs box36647_14_gram1000_run0 0 0 4 5 (139024183135517) false = box36647_14_gram1000_left := by decide +kernel

private def box36647_14_gram1000_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1000_run0 0 0 4 5 (139024183135517) true).map Grid.toRows)
private def box36647_14_gram1000_right : Option (Grid 11) := box36647_14_gram1000_rightRows.map Grid.ofRows
private theorem box36647_14_gram1000_right_eq : splitChild? row36647Orientation.signs box36647_14_gram1000_run0 0 0 4 5 (139024183135517) true = box36647_14_gram1000_right := by decide +kernel

private def box36647_14_gram1001_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1000_left.bind (run row36647Orientation.signs 8 0x615281a921a66184915481a995649154))).map Grid.toRows)
private def box36647_14_gram1001_run0 : Option (Grid 11) := box36647_14_gram1001_run0Rows.map Grid.ofRows
private theorem box36647_14_gram1001_run0_eq : (box36647_14_gram1000_left.bind (run row36647Orientation.signs 8 0x615281a921a66184915481a995649154)) = box36647_14_gram1001_run0 := by decide +kernel

private theorem box36647_14_gram1001_run : box36647_14_gram1000_left.bind (run row36647Orientation.signs 8 0x615281a921a66184915481a995649154) = box36647_14_gram1001_run0 :=
  box36647_14_gram1001_run0_eq

private def box36647_14_gram1001_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1001_run0 0 0 4 6 (-188337404563329) false).map Grid.toRows)
private def box36647_14_gram1001_left : Option (Grid 11) := box36647_14_gram1001_leftRows.map Grid.ofRows
private theorem box36647_14_gram1001_left_eq : splitChild? row36647Orientation.signs box36647_14_gram1001_run0 0 0 4 6 (-188337404563329) false = box36647_14_gram1001_left := by decide +kernel

private def box36647_14_gram1001_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1001_run0 0 0 4 6 (-188337404563329) true).map Grid.toRows)
private def box36647_14_gram1001_right : Option (Grid 11) := box36647_14_gram1001_rightRows.map Grid.ofRows
private theorem box36647_14_gram1001_right_eq : splitChild? row36647Orientation.signs box36647_14_gram1001_run0 0 0 4 6 (-188337404563329) true = box36647_14_gram1001_right := by decide +kernel

private def box36647_14_gram1002_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1001_left.bind (run row36647Orientation.signs 8 0x618482544251905181a995a6a9642154a0525042425142a621a6a4966184986495648654))).map Grid.toRows)
private def box36647_14_gram1002_run0 : Option (Grid 11) := box36647_14_gram1002_run0Rows.map Grid.ofRows
private theorem box36647_14_gram1002_run0_eq : (box36647_14_gram1001_left.bind (run row36647Orientation.signs 8 0x618482544251905181a995a6a9642154a0525042425142a621a6a4966184986495648654)) = box36647_14_gram1002_run0 := by decide +kernel

private def box36647_14_gram1002_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1002_run0.bind (run row36647Orientation.signs 8 0x618482544251905181a995a6a9642154a0525042))).map Grid.toRows)
private def box36647_14_gram1002_run8 : Option (Grid 11) := box36647_14_gram1002_run8Rows.map Grid.ofRows
private theorem box36647_14_gram1002_run8_eq : (box36647_14_gram1002_run0.bind (run row36647Orientation.signs 8 0x618482544251905181a995a6a9642154a0525042)) = box36647_14_gram1002_run8 := by decide +kernel

private def box36647_14_gram1002_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1002_run8.bind (run row36647Orientation.signs 2 0x61848254))).map Grid.toRows)
private def box36647_14_gram1002_run16 : Option (Grid 11) := box36647_14_gram1002_run16Rows.map Grid.ofRows
private theorem box36647_14_gram1002_run16_eq : (box36647_14_gram1002_run8.bind (run row36647Orientation.signs 2 0x61848254)) = box36647_14_gram1002_run16 := by decide +kernel

private theorem box36647_14_gram1002_run : box36647_14_gram1001_left.bind (run row36647Orientation.signs 18 0x618482544251905181a995a6a9642154a0525042425142a621a6a4966184986495648654) = box36647_14_gram1002_run16 :=
  run_from_eq row36647Orientation.signs 8 10 0x618482544251905181a995a6a9642154a0525042425142a621a6a4966184986495648654 box36647_14_gram1002_run0_eq (run_from_eq row36647Orientation.signs 8 2 0x618482544251905181a995a6a9642154a0525042 box36647_14_gram1002_run8_eq (box36647_14_gram1002_run16_eq))

private def box36647_14_gram1002_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1002_run16 0 0 5 6 (65054350993799) false).map Grid.toRows)
private def box36647_14_gram1002_left : Option (Grid 11) := box36647_14_gram1002_leftRows.map Grid.ofRows
private theorem box36647_14_gram1002_left_eq : splitChild? row36647Orientation.signs box36647_14_gram1002_run16 0 0 5 6 (65054350993799) false = box36647_14_gram1002_left := by decide +kernel

private def box36647_14_gram1002_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1002_run16 0 0 5 6 (65054350993799) true).map Grid.toRows)
private def box36647_14_gram1002_right : Option (Grid 11) := box36647_14_gram1002_rightRows.map Grid.ofRows
private theorem box36647_14_gram1002_right_eq : splitChild? row36647Orientation.signs box36647_14_gram1002_run16 0 0 5 6 (65054350993799) true = box36647_14_gram1002_right := by decide +kernel

private def box36647_14_gram1003_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1002_left.bind (run row36647Orientation.signs 7 0x92a67694a964a4657465a2656152))).map Grid.toRows)
private def box36647_14_gram1003_run0 : Option (Grid 11) := box36647_14_gram1003_run0Rows.map Grid.ofRows
private theorem box36647_14_gram1003_run0_eq : (box36647_14_gram1002_left.bind (run row36647Orientation.signs 7 0x92a67694a964a4657465a2656152)) = box36647_14_gram1003_run0 := by decide +kernel

private theorem box36647_14_gram1003_run : box36647_14_gram1002_left.bind (run row36647Orientation.signs 7 0x92a67694a964a4657465a2656152) = box36647_14_gram1003_run0 :=
  box36647_14_gram1003_run0_eq

private def box36647_14_gram1003_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1003_run0 0 0 4 5 (132860030457040) false).map Grid.toRows)
private def box36647_14_gram1003_left : Option (Grid 11) := box36647_14_gram1003_leftRows.map Grid.ofRows
private theorem box36647_14_gram1003_left_eq : splitChild? row36647Orientation.signs box36647_14_gram1003_run0 0 0 4 5 (132860030457040) false = box36647_14_gram1003_left := by decide +kernel

private def box36647_14_gram1003_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1003_run0 0 0 4 5 (132860030457040) true).map Grid.toRows)
private def box36647_14_gram1003_right : Option (Grid 11) := box36647_14_gram1003_rightRows.map Grid.ofRows
private theorem box36647_14_gram1003_right_eq : splitChild? row36647Orientation.signs box36647_14_gram1003_run0 0 0 4 5 (132860030457040) true = box36647_14_gram1003_right := by decide +kernel

private def box36647_14_gram1004_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1003_left.bind (run row36647Orientation.signs 8 0x40a880738742a0427042824040a88073874270428240807374928742a04280427042405182a992a674925042a961405150217495a4654265216592a495648254915461544251))).map Grid.toRows)
private def box36647_14_gram1004_run0 : Option (Grid 11) := box36647_14_gram1004_run0Rows.map Grid.ofRows
private theorem box36647_14_gram1004_run0_eq : (box36647_14_gram1003_left.bind (run row36647Orientation.signs 8 0x40a880738742a0427042824040a88073874270428240807374928742a04280427042405182a992a674925042a961405150217495a4654265216592a495648254915461544251)) = box36647_14_gram1004_run0 := by decide +kernel

private def box36647_14_gram1004_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1004_run0.bind (run row36647Orientation.signs 8 0x40a880738742a0427042824040a88073874270428240807374928742a04280427042405182a992a674925042a961405150217495a465))).map Grid.toRows)
private def box36647_14_gram1004_run8 : Option (Grid 11) := box36647_14_gram1004_run8Rows.map Grid.ofRows
private theorem box36647_14_gram1004_run8_eq : (box36647_14_gram1004_run0.bind (run row36647Orientation.signs 8 0x40a880738742a0427042824040a88073874270428240807374928742a04280427042405182a992a674925042a961405150217495a465)) = box36647_14_gram1004_run8 := by decide +kernel

private def box36647_14_gram1004_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1004_run8.bind (run row36647Orientation.signs 8 0x40a880738742a0427042824040a88073874270428240807374928742a04280427042405182a9))).map Grid.toRows)
private def box36647_14_gram1004_run16 : Option (Grid 11) := box36647_14_gram1004_run16Rows.map Grid.ofRows
private theorem box36647_14_gram1004_run16_eq : (box36647_14_gram1004_run8.bind (run row36647Orientation.signs 8 0x40a880738742a0427042824040a88073874270428240807374928742a04280427042405182a9)) = box36647_14_gram1004_run16 := by decide +kernel

private def box36647_14_gram1004_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1004_run16.bind (run row36647Orientation.signs 8 0x40a880738742a0427042824040a88073874270428240))).map Grid.toRows)
private def box36647_14_gram1004_run24 : Option (Grid 11) := box36647_14_gram1004_run24Rows.map Grid.ofRows
private theorem box36647_14_gram1004_run24_eq : (box36647_14_gram1004_run16.bind (run row36647Orientation.signs 8 0x40a880738742a0427042824040a88073874270428240)) = box36647_14_gram1004_run24 := by decide +kernel

private def box36647_14_gram1004_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1004_run24.bind (run row36647Orientation.signs 3 0x40a880738742))).map Grid.toRows)
private def box36647_14_gram1004_run32 : Option (Grid 11) := box36647_14_gram1004_run32Rows.map Grid.ofRows
private theorem box36647_14_gram1004_run32_eq : (box36647_14_gram1004_run24.bind (run row36647Orientation.signs 3 0x40a880738742)) = box36647_14_gram1004_run32 := by decide +kernel

private theorem box36647_14_gram1004_run : box36647_14_gram1003_left.bind (run row36647Orientation.signs 35 0x40a880738742a0427042824040a88073874270428240807374928742a04280427042405182a992a674925042a961405150217495a4654265216592a495648254915461544251) = box36647_14_gram1004_run32 :=
  run_from_eq row36647Orientation.signs 8 27 0x40a880738742a0427042824040a88073874270428240807374928742a04280427042405182a992a674925042a961405150217495a4654265216592a495648254915461544251 box36647_14_gram1004_run0_eq (run_from_eq row36647Orientation.signs 8 19 0x40a880738742a0427042824040a88073874270428240807374928742a04280427042405182a992a674925042a961405150217495a465 box36647_14_gram1004_run8_eq (run_from_eq row36647Orientation.signs 8 11 0x40a880738742a0427042824040a88073874270428240807374928742a04280427042405182a9 box36647_14_gram1004_run16_eq (run_from_eq row36647Orientation.signs 8 3 0x40a880738742a0427042824040a88073874270428240 box36647_14_gram1004_run24_eq (box36647_14_gram1004_run32_eq))))

def box36647_14_gram1004 : Tree 11 := .close 35 0x40a880738742a0427042824040a88073874270428240807374928742a04280427042405182a992a674925042a961405150217495a4654265216592a495648254915461544251
private theorem box36647_14_gram1004_checked : box36647_14_gram1004.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram1003_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram1004_run (by decide +kernel)

private def box36647_14_gram1005_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1003_right.bind (run row36647Orientation.signs 8 0x92839873924382439382438293724372873232103176638587657165637276913270312072a5a76571659154708374928742534270427691327095a692a680a4986471547492a0427042a791a9614051854182a6749686a492a481a4915450427691a465746542652165956486548254915471546154))).map Grid.toRows)
private def box36647_14_gram1005_run0 : Option (Grid 11) := box36647_14_gram1005_run0Rows.map Grid.ofRows
private theorem box36647_14_gram1005_run0_eq : (box36647_14_gram1003_right.bind (run row36647Orientation.signs 8 0x92839873924382439382438293724372873232103176638587657165637276913270312072a5a76571659154708374928742534270427691327095a692a680a4986471547492a0427042a791a9614051854182a6749686a492a481a4915450427691a465746542652165956486548254915471546154)) = box36647_14_gram1005_run0 := by decide +kernel

private def box36647_14_gram1005_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1005_run0.bind (run row36647Orientation.signs 8 0x92839873924382439382438293724372873232103176638587657165637276913270312072a5a76571659154708374928742534270427691327095a692a680a4986471547492a0427042a791a9614051854182a6749686a492a481a4915450427691a4657465))).map Grid.toRows)
private def box36647_14_gram1005_run8 : Option (Grid 11) := box36647_14_gram1005_run8Rows.map Grid.ofRows
private theorem box36647_14_gram1005_run8_eq : (box36647_14_gram1005_run0.bind (run row36647Orientation.signs 8 0x92839873924382439382438293724372873232103176638587657165637276913270312072a5a76571659154708374928742534270427691327095a692a680a4986471547492a0427042a791a9614051854182a6749686a492a481a4915450427691a4657465)) = box36647_14_gram1005_run8 := by decide +kernel

private def box36647_14_gram1005_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1005_run8.bind (run row36647Orientation.signs 8 0x92839873924382439382438293724372873232103176638587657165637276913270312072a5a76571659154708374928742534270427691327095a692a680a4986471547492a0427042a791a9614051854182a67496))).map Grid.toRows)
private def box36647_14_gram1005_run16 : Option (Grid 11) := box36647_14_gram1005_run16Rows.map Grid.ofRows
private theorem box36647_14_gram1005_run16_eq : (box36647_14_gram1005_run8.bind (run row36647Orientation.signs 8 0x92839873924382439382438293724372873232103176638587657165637276913270312072a5a76571659154708374928742534270427691327095a692a680a4986471547492a0427042a791a9614051854182a67496)) = box36647_14_gram1005_run16 := by decide +kernel

private def box36647_14_gram1005_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1005_run16.bind (run row36647Orientation.signs 8 0x92839873924382439382438293724372873232103176638587657165637276913270312072a5a76571659154708374928742534270427691327095a692a680a4986471547492))).map Grid.toRows)
private def box36647_14_gram1005_run24 : Option (Grid 11) := box36647_14_gram1005_run24Rows.map Grid.ofRows
private theorem box36647_14_gram1005_run24_eq : (box36647_14_gram1005_run16.bind (run row36647Orientation.signs 8 0x92839873924382439382438293724372873232103176638587657165637276913270312072a5a76571659154708374928742534270427691327095a692a680a4986471547492)) = box36647_14_gram1005_run24 := by decide +kernel

private def box36647_14_gram1005_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1005_run24.bind (run row36647Orientation.signs 8 0x92839873924382439382438293724372873232103176638587657165637276913270312072a5a7657165915470837492874253427042))).map Grid.toRows)
private def box36647_14_gram1005_run32 : Option (Grid 11) := box36647_14_gram1005_run32Rows.map Grid.ofRows
private theorem box36647_14_gram1005_run32_eq : (box36647_14_gram1005_run24.bind (run row36647Orientation.signs 8 0x92839873924382439382438293724372873232103176638587657165637276913270312072a5a7657165915470837492874253427042)) = box36647_14_gram1005_run32 := by decide +kernel

private def box36647_14_gram1005_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1005_run32.bind (run row36647Orientation.signs 8 0x92839873924382439382438293724372873232103176638587657165637276913270312072a5))).map Grid.toRows)
private def box36647_14_gram1005_run40 : Option (Grid 11) := box36647_14_gram1005_run40Rows.map Grid.ofRows
private theorem box36647_14_gram1005_run40_eq : (box36647_14_gram1005_run32.bind (run row36647Orientation.signs 8 0x92839873924382439382438293724372873232103176638587657165637276913270312072a5)) = box36647_14_gram1005_run40 := by decide +kernel

private def box36647_14_gram1005_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1005_run40.bind (run row36647Orientation.signs 8 0x92839873924382439382438293724372873232103176))).map Grid.toRows)
private def box36647_14_gram1005_run48 : Option (Grid 11) := box36647_14_gram1005_run48Rows.map Grid.ofRows
private theorem box36647_14_gram1005_run48_eq : (box36647_14_gram1005_run40.bind (run row36647Orientation.signs 8 0x92839873924382439382438293724372873232103176)) = box36647_14_gram1005_run48 := by decide +kernel

private def box36647_14_gram1005_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1005_run48.bind (run row36647Orientation.signs 3 0x928398739243))).map Grid.toRows)
private def box36647_14_gram1005_run56 : Option (Grid 11) := box36647_14_gram1005_run56Rows.map Grid.ofRows
private theorem box36647_14_gram1005_run56_eq : (box36647_14_gram1005_run48.bind (run row36647Orientation.signs 3 0x928398739243)) = box36647_14_gram1005_run56 := by decide +kernel

private theorem box36647_14_gram1005_run : box36647_14_gram1003_right.bind (run row36647Orientation.signs 59 0x92839873924382439382438293724372873232103176638587657165637276913270312072a5a76571659154708374928742534270427691327095a692a680a4986471547492a0427042a791a9614051854182a6749686a492a481a4915450427691a465746542652165956486548254915471546154) = box36647_14_gram1005_run56 :=
  run_from_eq row36647Orientation.signs 8 51 0x92839873924382439382438293724372873232103176638587657165637276913270312072a5a76571659154708374928742534270427691327095a692a680a4986471547492a0427042a791a9614051854182a6749686a492a481a4915450427691a465746542652165956486548254915471546154 box36647_14_gram1005_run0_eq (run_from_eq row36647Orientation.signs 8 43 0x92839873924382439382438293724372873232103176638587657165637276913270312072a5a76571659154708374928742534270427691327095a692a680a4986471547492a0427042a791a9614051854182a6749686a492a481a4915450427691a4657465 box36647_14_gram1005_run8_eq (run_from_eq row36647Orientation.signs 8 35 0x92839873924382439382438293724372873232103176638587657165637276913270312072a5a76571659154708374928742534270427691327095a692a680a4986471547492a0427042a791a9614051854182a67496 box36647_14_gram1005_run16_eq (run_from_eq row36647Orientation.signs 8 27 0x92839873924382439382438293724372873232103176638587657165637276913270312072a5a76571659154708374928742534270427691327095a692a680a4986471547492 box36647_14_gram1005_run24_eq (run_from_eq row36647Orientation.signs 8 19 0x92839873924382439382438293724372873232103176638587657165637276913270312072a5a7657165915470837492874253427042 box36647_14_gram1005_run32_eq (run_from_eq row36647Orientation.signs 8 11 0x92839873924382439382438293724372873232103176638587657165637276913270312072a5 box36647_14_gram1005_run40_eq (run_from_eq row36647Orientation.signs 8 3 0x92839873924382439382438293724372873232103176 box36647_14_gram1005_run48_eq (box36647_14_gram1005_run56_eq)))))))

def box36647_14_gram1005 : Tree 11 := .close 59 0x92839873924382439382438293724372873232103176638587657165637276913270312072a5a76571659154708374928742534270427691327095a692a680a4986471547492a0427042a791a9614051854182a6749686a492a481a4915450427691a465746542652165956486548254915471546154
private theorem box36647_14_gram1005_checked : box36647_14_gram1005.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram1003_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram1005_run (by decide +kernel)

def box36647_14_gram1003 : Tree 11 := .split 7 0x92a67694a964a4657465a2656152 4 5 (132860030457040) box36647_14_gram1004 box36647_14_gram1005
private theorem box36647_14_gram1003_checked : box36647_14_gram1003.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram1002_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram1003_run box36647_14_gram1003_left_eq box36647_14_gram1003_right_eq box36647_14_gram1004_checked box36647_14_gram1005_checked

private def box36647_14_gram1006_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1002_right.bind (run row36647Orientation.signs 8 0xa984a96498738743748243829372437287428732324093a843a842a67496a475a7657694a3848273748243824372a342873232407496438243727691327071547083874270427496769171547496769171547492749672a5a7658042a791769180a990a491547154a042405195a692a674967694a964504282a642a6a4657465a265956486546152))).map Grid.toRows)
private def box36647_14_gram1006_run0 : Option (Grid 11) := box36647_14_gram1006_run0Rows.map Grid.ofRows
private theorem box36647_14_gram1006_run0_eq : (box36647_14_gram1002_right.bind (run row36647Orientation.signs 8 0xa984a96498738743748243829372437287428732324093a843a842a67496a475a7657694a3848273748243824372a342873232407496438243727691327071547083874270427496769171547496769171547492749672a5a7658042a791769180a990a491547154a042405195a692a674967694a964504282a642a6a4657465a265956486546152)) = box36647_14_gram1006_run0 := by decide +kernel

private def box36647_14_gram1006_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1006_run0.bind (run row36647Orientation.signs 8 0xa984a96498738743748243829372437287428732324093a843a842a67496a475a7657694a3848273748243824372a342873232407496438243727691327071547083874270427496769171547496769171547492749672a5a7658042a791769180a990a491547154a042405195a692a674967694a9645042))).map Grid.toRows)
private def box36647_14_gram1006_run8 : Option (Grid 11) := box36647_14_gram1006_run8Rows.map Grid.ofRows
private theorem box36647_14_gram1006_run8_eq : (box36647_14_gram1006_run0.bind (run row36647Orientation.signs 8 0xa984a96498738743748243829372437287428732324093a843a842a67496a475a7657694a3848273748243824372a342873232407496438243727691327071547083874270427496769171547496769171547492749672a5a7658042a791769180a990a491547154a042405195a692a674967694a9645042)) = box36647_14_gram1006_run8 := by decide +kernel

private def box36647_14_gram1006_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1006_run8.bind (run row36647Orientation.signs 8 0xa984a96498738743748243829372437287428732324093a843a842a67496a475a7657694a3848273748243824372a342873232407496438243727691327071547083874270427496769171547496769171547492749672a5a7658042a791769180a990a491547154))).map Grid.toRows)
private def box36647_14_gram1006_run16 : Option (Grid 11) := box36647_14_gram1006_run16Rows.map Grid.ofRows
private theorem box36647_14_gram1006_run16_eq : (box36647_14_gram1006_run8.bind (run row36647Orientation.signs 8 0xa984a96498738743748243829372437287428732324093a843a842a67496a475a7657694a3848273748243824372a342873232407496438243727691327071547083874270427496769171547496769171547492749672a5a7658042a791769180a990a491547154)) = box36647_14_gram1006_run16 := by decide +kernel

private def box36647_14_gram1006_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1006_run16.bind (run row36647Orientation.signs 8 0xa984a96498738743748243829372437287428732324093a843a842a67496a475a7657694a3848273748243824372a342873232407496438243727691327071547083874270427496769171547496769171547492749672a5))).map Grid.toRows)
private def box36647_14_gram1006_run24 : Option (Grid 11) := box36647_14_gram1006_run24Rows.map Grid.ofRows
private theorem box36647_14_gram1006_run24_eq : (box36647_14_gram1006_run16.bind (run row36647Orientation.signs 8 0xa984a96498738743748243829372437287428732324093a843a842a67496a475a7657694a3848273748243824372a342873232407496438243727691327071547083874270427496769171547496769171547492749672a5)) = box36647_14_gram1006_run24 := by decide +kernel

private def box36647_14_gram1006_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1006_run24.bind (run row36647Orientation.signs 8 0xa984a96498738743748243829372437287428732324093a843a842a67496a475a7657694a3848273748243824372a342873232407496438243727691327071547083874270427496))).map Grid.toRows)
private def box36647_14_gram1006_run32 : Option (Grid 11) := box36647_14_gram1006_run32Rows.map Grid.ofRows
private theorem box36647_14_gram1006_run32_eq : (box36647_14_gram1006_run24.bind (run row36647Orientation.signs 8 0xa984a96498738743748243829372437287428732324093a843a842a67496a475a7657694a3848273748243824372a342873232407496438243727691327071547083874270427496)) = box36647_14_gram1006_run32 := by decide +kernel

private def box36647_14_gram1006_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1006_run32.bind (run row36647Orientation.signs 8 0xa984a96498738743748243829372437287428732324093a843a842a67496a475a7657694a3848273748243824372a3428732324074964382))).map Grid.toRows)
private def box36647_14_gram1006_run40 : Option (Grid 11) := box36647_14_gram1006_run40Rows.map Grid.ofRows
private theorem box36647_14_gram1006_run40_eq : (box36647_14_gram1006_run32.bind (run row36647Orientation.signs 8 0xa984a96498738743748243829372437287428732324093a843a842a67496a475a7657694a3848273748243824372a3428732324074964382)) = box36647_14_gram1006_run40 := by decide +kernel

private def box36647_14_gram1006_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1006_run40.bind (run row36647Orientation.signs 8 0xa984a96498738743748243829372437287428732324093a843a842a67496a475a7657694a3848273))).map Grid.toRows)
private def box36647_14_gram1006_run48 : Option (Grid 11) := box36647_14_gram1006_run48Rows.map Grid.ofRows
private theorem box36647_14_gram1006_run48_eq : (box36647_14_gram1006_run40.bind (run row36647Orientation.signs 8 0xa984a96498738743748243829372437287428732324093a843a842a67496a475a7657694a3848273)) = box36647_14_gram1006_run48 := by decide +kernel

private def box36647_14_gram1006_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1006_run48.bind (run row36647Orientation.signs 8 0xa984a96498738743748243829372437287428732324093a8))).map Grid.toRows)
private def box36647_14_gram1006_run56 : Option (Grid 11) := box36647_14_gram1006_run56Rows.map Grid.ofRows
private theorem box36647_14_gram1006_run56_eq : (box36647_14_gram1006_run48.bind (run row36647Orientation.signs 8 0xa984a96498738743748243829372437287428732324093a8)) = box36647_14_gram1006_run56 := by decide +kernel

private def box36647_14_gram1006_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1006_run56.bind (run row36647Orientation.signs 4 0xa984a96498738743))).map Grid.toRows)
private def box36647_14_gram1006_run64 : Option (Grid 11) := box36647_14_gram1006_run64Rows.map Grid.ofRows
private theorem box36647_14_gram1006_run64_eq : (box36647_14_gram1006_run56.bind (run row36647Orientation.signs 4 0xa984a96498738743)) = box36647_14_gram1006_run64 := by decide +kernel

private theorem box36647_14_gram1006_run : box36647_14_gram1002_right.bind (run row36647Orientation.signs 68 0xa984a96498738743748243829372437287428732324093a843a842a67496a475a7657694a3848273748243824372a342873232407496438243727691327071547083874270427496769171547496769171547492749672a5a7658042a791769180a990a491547154a042405195a692a674967694a964504282a642a6a4657465a265956486546152) = box36647_14_gram1006_run64 :=
  run_from_eq row36647Orientation.signs 8 60 0xa984a96498738743748243829372437287428732324093a843a842a67496a475a7657694a3848273748243824372a342873232407496438243727691327071547083874270427496769171547496769171547492749672a5a7658042a791769180a990a491547154a042405195a692a674967694a964504282a642a6a4657465a265956486546152 box36647_14_gram1006_run0_eq (run_from_eq row36647Orientation.signs 8 52 0xa984a96498738743748243829372437287428732324093a843a842a67496a475a7657694a3848273748243824372a342873232407496438243727691327071547083874270427496769171547496769171547492749672a5a7658042a791769180a990a491547154a042405195a692a674967694a9645042 box36647_14_gram1006_run8_eq (run_from_eq row36647Orientation.signs 8 44 0xa984a96498738743748243829372437287428732324093a843a842a67496a475a7657694a3848273748243824372a342873232407496438243727691327071547083874270427496769171547496769171547492749672a5a7658042a791769180a990a491547154 box36647_14_gram1006_run16_eq (run_from_eq row36647Orientation.signs 8 36 0xa984a96498738743748243829372437287428732324093a843a842a67496a475a7657694a3848273748243824372a342873232407496438243727691327071547083874270427496769171547496769171547492749672a5 box36647_14_gram1006_run24_eq (run_from_eq row36647Orientation.signs 8 28 0xa984a96498738743748243829372437287428732324093a843a842a67496a475a7657694a3848273748243824372a342873232407496438243727691327071547083874270427496 box36647_14_gram1006_run32_eq (run_from_eq row36647Orientation.signs 8 20 0xa984a96498738743748243829372437287428732324093a843a842a67496a475a7657694a3848273748243824372a3428732324074964382 box36647_14_gram1006_run40_eq (run_from_eq row36647Orientation.signs 8 12 0xa984a96498738743748243829372437287428732324093a843a842a67496a475a7657694a3848273 box36647_14_gram1006_run48_eq (run_from_eq row36647Orientation.signs 8 4 0xa984a96498738743748243829372437287428732324093a8 box36647_14_gram1006_run56_eq (box36647_14_gram1006_run64_eq))))))))

def box36647_14_gram1006 : Tree 11 := .close 68 0xa984a96498738743748243829372437287428732324093a843a842a67496a475a7657694a3848273748243824372a342873232407496438243727691327071547083874270427496769171547496769171547492749672a5a7658042a791769180a990a491547154a042405195a692a674967694a964504282a642a6a4657465a265956486546152
private theorem box36647_14_gram1006_checked : box36647_14_gram1006.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram1002_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram1006_run (by decide +kernel)

def box36647_14_gram1002 : Tree 11 := .split 18 0x618482544251905181a995a6a9642154a0525042425142a621a6a4966184986495648654 5 6 (65054350993799) box36647_14_gram1003 box36647_14_gram1006
private theorem box36647_14_gram1002_checked : box36647_14_gram1002.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram1001_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram1002_run box36647_14_gram1002_left_eq box36647_14_gram1002_right_eq box36647_14_gram1003_checked box36647_14_gram1006_checked

private def box36647_14_gram1007_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1001_right.bind (run row36647Orientation.signs 8 0xa9618254915461546152a0525042425142a621a6618498649564))).map Grid.toRows)
private def box36647_14_gram1007_run0 : Option (Grid 11) := box36647_14_gram1007_run0Rows.map Grid.ofRows
private theorem box36647_14_gram1007_run0_eq : (box36647_14_gram1001_right.bind (run row36647Orientation.signs 8 0xa9618254915461546152a0525042425142a621a6618498649564)) = box36647_14_gram1007_run0 := by decide +kernel

private def box36647_14_gram1007_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1007_run0.bind (run row36647Orientation.signs 5 0xa9618254915461546152))).map Grid.toRows)
private def box36647_14_gram1007_run8 : Option (Grid 11) := box36647_14_gram1007_run8Rows.map Grid.ofRows
private theorem box36647_14_gram1007_run8_eq : (box36647_14_gram1007_run0.bind (run row36647Orientation.signs 5 0xa9618254915461546152)) = box36647_14_gram1007_run8 := by decide +kernel

private theorem box36647_14_gram1007_run : box36647_14_gram1001_right.bind (run row36647Orientation.signs 13 0xa9618254915461546152a0525042425142a621a6618498649564) = box36647_14_gram1007_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0xa9618254915461546152a0525042425142a621a6618498649564 box36647_14_gram1007_run0_eq (box36647_14_gram1007_run8_eq)

private def box36647_14_gram1007_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1007_run8 0 0 5 6 (65054350993799) false).map Grid.toRows)
private def box36647_14_gram1007_left : Option (Grid 11) := box36647_14_gram1007_leftRows.map Grid.ofRows
private theorem box36647_14_gram1007_left_eq : splitChild? row36647Orientation.signs box36647_14_gram1007_run8 0 0 5 6 (65054350993799) false = box36647_14_gram1007_left := by decide +kernel

private def box36647_14_gram1007_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1007_run8 0 0 5 6 (65054350993799) true).map Grid.toRows)
private def box36647_14_gram1007_right : Option (Grid 11) := box36647_14_gram1007_rightRows.map Grid.ofRows
private theorem box36647_14_gram1007_right_eq : splitChild? row36647Orientation.signs box36647_14_gram1007_run8 0 0 5 6 (65054350993799) true = box36647_14_gram1007_right := by decide +kernel

private def box36647_14_gram1008_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1007_left.bind (run row36647Orientation.signs 8 0xa0848073a0427042a48040a8a08480738742a0428042704282408073749287427042405182a992a674925042a9614051502192a67495a465a26542652165956461546152))).map Grid.toRows)
private def box36647_14_gram1008_run0 : Option (Grid 11) := box36647_14_gram1008_run0Rows.map Grid.ofRows
private theorem box36647_14_gram1008_run0_eq : (box36647_14_gram1007_left.bind (run row36647Orientation.signs 8 0xa0848073a0427042a48040a8a08480738742a0428042704282408073749287427042405182a992a674925042a9614051502192a67495a465a26542652165956461546152)) = box36647_14_gram1008_run0 := by decide +kernel

private def box36647_14_gram1008_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1008_run0.bind (run row36647Orientation.signs 8 0xa0848073a0427042a48040a8a08480738742a0428042704282408073749287427042405182a992a674925042a9614051502192a6))).map Grid.toRows)
private def box36647_14_gram1008_run8 : Option (Grid 11) := box36647_14_gram1008_run8Rows.map Grid.ofRows
private theorem box36647_14_gram1008_run8_eq : (box36647_14_gram1008_run0.bind (run row36647Orientation.signs 8 0xa0848073a0427042a48040a8a08480738742a0428042704282408073749287427042405182a992a674925042a9614051502192a6)) = box36647_14_gram1008_run8 := by decide +kernel

private def box36647_14_gram1008_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1008_run8.bind (run row36647Orientation.signs 8 0xa0848073a0427042a48040a8a08480738742a04280427042824080737492874270424051))).map Grid.toRows)
private def box36647_14_gram1008_run16 : Option (Grid 11) := box36647_14_gram1008_run16Rows.map Grid.ofRows
private theorem box36647_14_gram1008_run16_eq : (box36647_14_gram1008_run8.bind (run row36647Orientation.signs 8 0xa0848073a0427042a48040a8a08480738742a04280427042824080737492874270424051)) = box36647_14_gram1008_run16 := by decide +kernel

private def box36647_14_gram1008_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1008_run16.bind (run row36647Orientation.signs 8 0xa0848073a0427042a48040a8a08480738742a042))).map Grid.toRows)
private def box36647_14_gram1008_run24 : Option (Grid 11) := box36647_14_gram1008_run24Rows.map Grid.ofRows
private theorem box36647_14_gram1008_run24_eq : (box36647_14_gram1008_run16.bind (run row36647Orientation.signs 8 0xa0848073a0427042a48040a8a08480738742a042)) = box36647_14_gram1008_run24 := by decide +kernel

private def box36647_14_gram1008_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1008_run24.bind (run row36647Orientation.signs 2 0xa0848073))).map Grid.toRows)
private def box36647_14_gram1008_run32 : Option (Grid 11) := box36647_14_gram1008_run32Rows.map Grid.ofRows
private theorem box36647_14_gram1008_run32_eq : (box36647_14_gram1008_run24.bind (run row36647Orientation.signs 2 0xa0848073)) = box36647_14_gram1008_run32 := by decide +kernel

private theorem box36647_14_gram1008_run : box36647_14_gram1007_left.bind (run row36647Orientation.signs 34 0xa0848073a0427042a48040a8a08480738742a0428042704282408073749287427042405182a992a674925042a9614051502192a67495a465a26542652165956461546152) = box36647_14_gram1008_run32 :=
  run_from_eq row36647Orientation.signs 8 26 0xa0848073a0427042a48040a8a08480738742a0428042704282408073749287427042405182a992a674925042a9614051502192a67495a465a26542652165956461546152 box36647_14_gram1008_run0_eq (run_from_eq row36647Orientation.signs 8 18 0xa0848073a0427042a48040a8a08480738742a0428042704282408073749287427042405182a992a674925042a9614051502192a6 box36647_14_gram1008_run8_eq (run_from_eq row36647Orientation.signs 8 10 0xa0848073a0427042a48040a8a08480738742a04280427042824080737492874270424051 box36647_14_gram1008_run16_eq (run_from_eq row36647Orientation.signs 8 2 0xa0848073a0427042a48040a8a08480738742a042 box36647_14_gram1008_run24_eq (box36647_14_gram1008_run32_eq))))

def box36647_14_gram1008 : Tree 11 := .close 34 0xa0848073a0427042a48040a8a08480738742a0428042704282408073749287427042405182a992a674925042a9614051502192a67495a465a26542652165956461546152
private theorem box36647_14_gram1008_checked : box36647_14_gram1008.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram1007_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram1008_run (by decide +kernel)

private def box36647_14_gram1009_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1007_right.bind (run row36647Orientation.signs 8 0x3210328782a6317672a5a78586758765716586947694638474824382987263724372873282403240312040a8807343828742327082407083807387427042749292a672a5a79174967165a04280427691a9614051854171957694915450424051502181a982a6a4657465a265426521659564865461546152))).map Grid.toRows)
private def box36647_14_gram1009_run0 : Option (Grid 11) := box36647_14_gram1009_run0Rows.map Grid.ofRows
private theorem box36647_14_gram1009_run0_eq : (box36647_14_gram1007_right.bind (run row36647Orientation.signs 8 0x3210328782a6317672a5a78586758765716586947694638474824382987263724372873282403240312040a8807343828742327082407083807387427042749292a672a5a79174967165a04280427691a9614051854171957694915450424051502181a982a6a4657465a265426521659564865461546152)) = box36647_14_gram1009_run0 := by decide +kernel

private def box36647_14_gram1009_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1009_run0.bind (run row36647Orientation.signs 8 0x3210328782a6317672a5a78586758765716586947694638474824382987263724372873282403240312040a8807343828742327082407083807387427042749292a672a5a79174967165a04280427691a9614051854171957694915450424051502181a982a6a465))).map Grid.toRows)
private def box36647_14_gram1009_run8 : Option (Grid 11) := box36647_14_gram1009_run8Rows.map Grid.ofRows
private theorem box36647_14_gram1009_run8_eq : (box36647_14_gram1009_run0.bind (run row36647Orientation.signs 8 0x3210328782a6317672a5a78586758765716586947694638474824382987263724372873282403240312040a8807343828742327082407083807387427042749292a672a5a79174967165a04280427691a9614051854171957694915450424051502181a982a6a465)) = box36647_14_gram1009_run8 := by decide +kernel

private def box36647_14_gram1009_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1009_run8.bind (run row36647Orientation.signs 8 0x3210328782a6317672a5a78586758765716586947694638474824382987263724372873282403240312040a8807343828742327082407083807387427042749292a672a5a79174967165a04280427691a961405185417195))).map Grid.toRows)
private def box36647_14_gram1009_run16 : Option (Grid 11) := box36647_14_gram1009_run16Rows.map Grid.ofRows
private theorem box36647_14_gram1009_run16_eq : (box36647_14_gram1009_run8.bind (run row36647Orientation.signs 8 0x3210328782a6317672a5a78586758765716586947694638474824382987263724372873282403240312040a8807343828742327082407083807387427042749292a672a5a79174967165a04280427691a961405185417195)) = box36647_14_gram1009_run16 := by decide +kernel

private def box36647_14_gram1009_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1009_run16.bind (run row36647Orientation.signs 8 0x3210328782a6317672a5a78586758765716586947694638474824382987263724372873282403240312040a8807343828742327082407083807387427042749292a672a5a7917496))).map Grid.toRows)
private def box36647_14_gram1009_run24 : Option (Grid 11) := box36647_14_gram1009_run24Rows.map Grid.ofRows
private theorem box36647_14_gram1009_run24_eq : (box36647_14_gram1009_run16.bind (run row36647Orientation.signs 8 0x3210328782a6317672a5a78586758765716586947694638474824382987263724372873282403240312040a8807343828742327082407083807387427042749292a672a5a7917496)) = box36647_14_gram1009_run24 := by decide +kernel

private def box36647_14_gram1009_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1009_run24.bind (run row36647Orientation.signs 8 0x3210328782a6317672a5a78586758765716586947694638474824382987263724372873282403240312040a8807343828742327082407083))).map Grid.toRows)
private def box36647_14_gram1009_run32 : Option (Grid 11) := box36647_14_gram1009_run32Rows.map Grid.ofRows
private theorem box36647_14_gram1009_run32_eq : (box36647_14_gram1009_run24.bind (run row36647Orientation.signs 8 0x3210328782a6317672a5a78586758765716586947694638474824382987263724372873282403240312040a8807343828742327082407083)) = box36647_14_gram1009_run32 := by decide +kernel

private def box36647_14_gram1009_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1009_run32.bind (run row36647Orientation.signs 8 0x3210328782a6317672a5a78586758765716586947694638474824382987263724372873282403240))).map Grid.toRows)
private def box36647_14_gram1009_run40 : Option (Grid 11) := box36647_14_gram1009_run40Rows.map Grid.ofRows
private theorem box36647_14_gram1009_run40_eq : (box36647_14_gram1009_run32.bind (run row36647Orientation.signs 8 0x3210328782a6317672a5a78586758765716586947694638474824382987263724372873282403240)) = box36647_14_gram1009_run40 := by decide +kernel

private def box36647_14_gram1009_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1009_run40.bind (run row36647Orientation.signs 8 0x3210328782a6317672a5a785867587657165869476946384))).map Grid.toRows)
private def box36647_14_gram1009_run48 : Option (Grid 11) := box36647_14_gram1009_run48Rows.map Grid.ofRows
private theorem box36647_14_gram1009_run48_eq : (box36647_14_gram1009_run40.bind (run row36647Orientation.signs 8 0x3210328782a6317672a5a785867587657165869476946384)) = box36647_14_gram1009_run48 := by decide +kernel

private def box36647_14_gram1009_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1009_run48.bind (run row36647Orientation.signs 4 0x3210328782a63176))).map Grid.toRows)
private def box36647_14_gram1009_run56 : Option (Grid 11) := box36647_14_gram1009_run56Rows.map Grid.ofRows
private theorem box36647_14_gram1009_run56_eq : (box36647_14_gram1009_run48.bind (run row36647Orientation.signs 4 0x3210328782a63176)) = box36647_14_gram1009_run56 := by decide +kernel

private theorem box36647_14_gram1009_run : box36647_14_gram1007_right.bind (run row36647Orientation.signs 60 0x3210328782a6317672a5a78586758765716586947694638474824382987263724372873282403240312040a8807343828742327082407083807387427042749292a672a5a79174967165a04280427691a9614051854171957694915450424051502181a982a6a4657465a265426521659564865461546152) = box36647_14_gram1009_run56 :=
  run_from_eq row36647Orientation.signs 8 52 0x3210328782a6317672a5a78586758765716586947694638474824382987263724372873282403240312040a8807343828742327082407083807387427042749292a672a5a79174967165a04280427691a9614051854171957694915450424051502181a982a6a4657465a265426521659564865461546152 box36647_14_gram1009_run0_eq (run_from_eq row36647Orientation.signs 8 44 0x3210328782a6317672a5a78586758765716586947694638474824382987263724372873282403240312040a8807343828742327082407083807387427042749292a672a5a79174967165a04280427691a9614051854171957694915450424051502181a982a6a465 box36647_14_gram1009_run8_eq (run_from_eq row36647Orientation.signs 8 36 0x3210328782a6317672a5a78586758765716586947694638474824382987263724372873282403240312040a8807343828742327082407083807387427042749292a672a5a79174967165a04280427691a961405185417195 box36647_14_gram1009_run16_eq (run_from_eq row36647Orientation.signs 8 28 0x3210328782a6317672a5a78586758765716586947694638474824382987263724372873282403240312040a8807343828742327082407083807387427042749292a672a5a7917496 box36647_14_gram1009_run24_eq (run_from_eq row36647Orientation.signs 8 20 0x3210328782a6317672a5a78586758765716586947694638474824382987263724372873282403240312040a8807343828742327082407083 box36647_14_gram1009_run32_eq (run_from_eq row36647Orientation.signs 8 12 0x3210328782a6317672a5a78586758765716586947694638474824382987263724372873282403240 box36647_14_gram1009_run40_eq (run_from_eq row36647Orientation.signs 8 4 0x3210328782a6317672a5a785867587657165869476946384 box36647_14_gram1009_run48_eq (box36647_14_gram1009_run56_eq)))))))

def box36647_14_gram1009 : Tree 11 := .close 60 0x3210328782a6317672a5a78586758765716586947694638474824382987263724372873282403240312040a8807343828742327082407083807387427042749292a672a5a79174967165a04280427691a9614051854171957694915450424051502181a982a6a4657465a265426521659564865461546152
private theorem box36647_14_gram1009_checked : box36647_14_gram1009.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram1007_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram1009_run (by decide +kernel)

def box36647_14_gram1007 : Tree 11 := .split 13 0xa9618254915461546152a0525042425142a621a6618498649564 5 6 (65054350993799) box36647_14_gram1008 box36647_14_gram1009
private theorem box36647_14_gram1007_checked : box36647_14_gram1007.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram1001_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram1007_run box36647_14_gram1007_left_eq box36647_14_gram1007_right_eq box36647_14_gram1008_checked box36647_14_gram1009_checked

def box36647_14_gram1001 : Tree 11 := .split 8 0x615281a921a66184915481a995649154 4 6 (-188337404563329) box36647_14_gram1002 box36647_14_gram1007
private theorem box36647_14_gram1001_checked : box36647_14_gram1001.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram1000_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram1001_run box36647_14_gram1001_left_eq box36647_14_gram1001_right_eq box36647_14_gram1002_checked box36647_14_gram1007_checked

private def box36647_14_gram1010_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1000_right.bind (run row36647Orientation.signs 8 0x81a995a6915495a1a96195a66184915495a1a96181a96184915481a995a6a9616184915481a995a6a961615221a661847154615281a921a992a6746591a4a964956486548154a451))).map Grid.toRows)
private def box36647_14_gram1010_run0 : Option (Grid 11) := box36647_14_gram1010_run0Rows.map Grid.ofRows
private theorem box36647_14_gram1010_run0_eq : (box36647_14_gram1000_right.bind (run row36647Orientation.signs 8 0x81a995a6915495a1a96195a66184915495a1a96181a96184915481a995a6a9616184915481a995a6a961615221a661847154615281a921a992a6746591a4a964956486548154a451)) = box36647_14_gram1010_run0 := by decide +kernel

private def box36647_14_gram1010_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1010_run0.bind (run row36647Orientation.signs 8 0x81a995a6915495a1a96195a66184915495a1a96181a96184915481a995a6a9616184915481a995a6a961615221a661847154615281a921a9))).map Grid.toRows)
private def box36647_14_gram1010_run8 : Option (Grid 11) := box36647_14_gram1010_run8Rows.map Grid.ofRows
private theorem box36647_14_gram1010_run8_eq : (box36647_14_gram1010_run0.bind (run row36647Orientation.signs 8 0x81a995a6915495a1a96195a66184915495a1a96181a96184915481a995a6a9616184915481a995a6a961615221a661847154615281a921a9)) = box36647_14_gram1010_run8 := by decide +kernel

private def box36647_14_gram1010_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1010_run8.bind (run row36647Orientation.signs 8 0x81a995a6915495a1a96195a66184915495a1a96181a96184915481a995a6a9616184915481a995a6))).map Grid.toRows)
private def box36647_14_gram1010_run16 : Option (Grid 11) := box36647_14_gram1010_run16Rows.map Grid.ofRows
private theorem box36647_14_gram1010_run16_eq : (box36647_14_gram1010_run8.bind (run row36647Orientation.signs 8 0x81a995a6915495a1a96195a66184915495a1a96181a96184915481a995a6a9616184915481a995a6)) = box36647_14_gram1010_run16 := by decide +kernel

private def box36647_14_gram1010_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1010_run16.bind (run row36647Orientation.signs 8 0x81a995a6915495a1a96195a66184915495a1a96181a96184))).map Grid.toRows)
private def box36647_14_gram1010_run24 : Option (Grid 11) := box36647_14_gram1010_run24Rows.map Grid.ofRows
private theorem box36647_14_gram1010_run24_eq : (box36647_14_gram1010_run16.bind (run row36647Orientation.signs 8 0x81a995a6915495a1a96195a66184915495a1a96181a96184)) = box36647_14_gram1010_run24 := by decide +kernel

private def box36647_14_gram1010_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1010_run24.bind (run row36647Orientation.signs 4 0x81a995a6915495a1))).map Grid.toRows)
private def box36647_14_gram1010_run32 : Option (Grid 11) := box36647_14_gram1010_run32Rows.map Grid.ofRows
private theorem box36647_14_gram1010_run32_eq : (box36647_14_gram1010_run24.bind (run row36647Orientation.signs 4 0x81a995a6915495a1)) = box36647_14_gram1010_run32 := by decide +kernel

private theorem box36647_14_gram1010_run : box36647_14_gram1000_right.bind (run row36647Orientation.signs 36 0x81a995a6915495a1a96195a66184915495a1a96181a96184915481a995a6a9616184915481a995a6a961615221a661847154615281a921a992a6746591a4a964956486548154a451) = box36647_14_gram1010_run32 :=
  run_from_eq row36647Orientation.signs 8 28 0x81a995a6915495a1a96195a66184915495a1a96181a96184915481a995a6a9616184915481a995a6a961615221a661847154615281a921a992a6746591a4a964956486548154a451 box36647_14_gram1010_run0_eq (run_from_eq row36647Orientation.signs 8 20 0x81a995a6915495a1a96195a66184915495a1a96181a96184915481a995a6a9616184915481a995a6a961615221a661847154615281a921a9 box36647_14_gram1010_run8_eq (run_from_eq row36647Orientation.signs 8 12 0x81a995a6915495a1a96195a66184915495a1a96181a96184915481a995a6a9616184915481a995a6 box36647_14_gram1010_run16_eq (run_from_eq row36647Orientation.signs 8 4 0x81a995a6915495a1a96195a66184915495a1a96181a96184 box36647_14_gram1010_run24_eq (box36647_14_gram1010_run32_eq))))

private def box36647_14_gram1010_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1010_run32 0 0 4 6 (-188337404563329) false).map Grid.toRows)
private def box36647_14_gram1010_left : Option (Grid 11) := box36647_14_gram1010_leftRows.map Grid.ofRows
private theorem box36647_14_gram1010_left_eq : splitChild? row36647Orientation.signs box36647_14_gram1010_run32 0 0 4 6 (-188337404563329) false = box36647_14_gram1010_left := by decide +kernel

private def box36647_14_gram1010_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1010_run32 0 0 4 6 (-188337404563329) true).map Grid.toRows)
private def box36647_14_gram1010_right : Option (Grid 11) := box36647_14_gram1010_rightRows.map Grid.ofRows
private theorem box36647_14_gram1010_right_eq : splitChild? row36647Orientation.signs box36647_14_gram1010_run32 0 0 4 6 (-188337404563329) true = box36647_14_gram1010_right := by decide +kernel

private def box36647_14_gram1011_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1010_left.bind (run row36647Orientation.signs 8 0x5473438243725362321063a853973197749693a47694a38471547482438293724372a34287323240749643827691425140513240312043a8a385216561847154534250424051854182a6749642a586a495a481a4a96450427691a475a7657154a791769142a67496a254825491547154769142517496216595a4a964915471547691a4967465769495846184986495648654915495a1))).map Grid.toRows)
private def box36647_14_gram1011_run0 : Option (Grid 11) := box36647_14_gram1011_run0Rows.map Grid.ofRows
private theorem box36647_14_gram1011_run0_eq : (box36647_14_gram1010_left.bind (run row36647Orientation.signs 8 0x5473438243725362321063a853973197749693a47694a38471547482438293724372a34287323240749643827691425140513240312043a8a385216561847154534250424051854182a6749642a586a495a481a4a96450427691a475a7657154a791769142a67496a254825491547154769142517496216595a4a964915471547691a4967465769495846184986495648654915495a1)) = box36647_14_gram1011_run0 := by decide +kernel

private def box36647_14_gram1011_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1011_run0.bind (run row36647Orientation.signs 8 0x5473438243725362321063a853973197749693a47694a38471547482438293724372a34287323240749643827691425140513240312043a8a385216561847154534250424051854182a6749642a586a495a481a4a96450427691a475a7657154a791769142a67496a254825491547154769142517496216595a4a964915471547691a4967465))).map Grid.toRows)
private def box36647_14_gram1011_run8 : Option (Grid 11) := box36647_14_gram1011_run8Rows.map Grid.ofRows
private theorem box36647_14_gram1011_run8_eq : (box36647_14_gram1011_run0.bind (run row36647Orientation.signs 8 0x5473438243725362321063a853973197749693a47694a38471547482438293724372a34287323240749643827691425140513240312043a8a385216561847154534250424051854182a6749642a586a495a481a4a96450427691a475a7657154a791769142a67496a254825491547154769142517496216595a4a964915471547691a4967465)) = box36647_14_gram1011_run8 := by decide +kernel

private def box36647_14_gram1011_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1011_run8.bind (run row36647Orientation.signs 8 0x5473438243725362321063a853973197749693a47694a38471547482438293724372a34287323240749643827691425140513240312043a8a385216561847154534250424051854182a6749642a586a495a481a4a96450427691a475a7657154a791769142a67496a254825491547154769142517496))).map Grid.toRows)
private def box36647_14_gram1011_run16 : Option (Grid 11) := box36647_14_gram1011_run16Rows.map Grid.ofRows
private theorem box36647_14_gram1011_run16_eq : (box36647_14_gram1011_run8.bind (run row36647Orientation.signs 8 0x5473438243725362321063a853973197749693a47694a38471547482438293724372a34287323240749643827691425140513240312043a8a385216561847154534250424051854182a6749642a586a495a481a4a96450427691a475a7657154a791769142a67496a254825491547154769142517496)) = box36647_14_gram1011_run16 := by decide +kernel

private def box36647_14_gram1011_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1011_run16.bind (run row36647Orientation.signs 8 0x5473438243725362321063a853973197749693a47694a38471547482438293724372a34287323240749643827691425140513240312043a8a385216561847154534250424051854182a6749642a586a495a481a4a96450427691a475a7657154a791769142a6))).map Grid.toRows)
private def box36647_14_gram1011_run24 : Option (Grid 11) := box36647_14_gram1011_run24Rows.map Grid.ofRows
private theorem box36647_14_gram1011_run24_eq : (box36647_14_gram1011_run16.bind (run row36647Orientation.signs 8 0x5473438243725362321063a853973197749693a47694a38471547482438293724372a34287323240749643827691425140513240312043a8a385216561847154534250424051854182a6749642a586a495a481a4a96450427691a475a7657154a791769142a6)) = box36647_14_gram1011_run24 := by decide +kernel

private def box36647_14_gram1011_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1011_run24.bind (run row36647Orientation.signs 8 0x5473438243725362321063a853973197749693a47694a38471547482438293724372a34287323240749643827691425140513240312043a8a385216561847154534250424051854182a6749642a586a495a481a4a964))).map Grid.toRows)
private def box36647_14_gram1011_run32 : Option (Grid 11) := box36647_14_gram1011_run32Rows.map Grid.ofRows
private theorem box36647_14_gram1011_run32_eq : (box36647_14_gram1011_run24.bind (run row36647Orientation.signs 8 0x5473438243725362321063a853973197749693a47694a38471547482438293724372a34287323240749643827691425140513240312043a8a385216561847154534250424051854182a6749642a586a495a481a4a964)) = box36647_14_gram1011_run32 := by decide +kernel

private def box36647_14_gram1011_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1011_run32.bind (run row36647Orientation.signs 8 0x5473438243725362321063a853973197749693a47694a38471547482438293724372a34287323240749643827691425140513240312043a8a385216561847154534250424051))).map Grid.toRows)
private def box36647_14_gram1011_run40 : Option (Grid 11) := box36647_14_gram1011_run40Rows.map Grid.ofRows
private theorem box36647_14_gram1011_run40_eq : (box36647_14_gram1011_run32.bind (run row36647Orientation.signs 8 0x5473438243725362321063a853973197749693a47694a38471547482438293724372a34287323240749643827691425140513240312043a8a385216561847154534250424051)) = box36647_14_gram1011_run40 := by decide +kernel

private def box36647_14_gram1011_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1011_run40.bind (run row36647Orientation.signs 8 0x5473438243725362321063a853973197749693a47694a38471547482438293724372a342873232407496438276914251405132403120))).map Grid.toRows)
private def box36647_14_gram1011_run48 : Option (Grid 11) := box36647_14_gram1011_run48Rows.map Grid.ofRows
private theorem box36647_14_gram1011_run48_eq : (box36647_14_gram1011_run40.bind (run row36647Orientation.signs 8 0x5473438243725362321063a853973197749693a47694a38471547482438293724372a342873232407496438276914251405132403120)) = box36647_14_gram1011_run48 := by decide +kernel

private def box36647_14_gram1011_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1011_run48.bind (run row36647Orientation.signs 8 0x5473438243725362321063a853973197749693a47694a38471547482438293724372a3428732))).map Grid.toRows)
private def box36647_14_gram1011_run56 : Option (Grid 11) := box36647_14_gram1011_run56Rows.map Grid.ofRows
private theorem box36647_14_gram1011_run56_eq : (box36647_14_gram1011_run48.bind (run row36647Orientation.signs 8 0x5473438243725362321063a853973197749693a47694a38471547482438293724372a3428732)) = box36647_14_gram1011_run56 := by decide +kernel

private def box36647_14_gram1011_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1011_run56.bind (run row36647Orientation.signs 8 0x5473438243725362321063a853973197749693a47694))).map Grid.toRows)
private def box36647_14_gram1011_run64 : Option (Grid 11) := box36647_14_gram1011_run64Rows.map Grid.ofRows
private theorem box36647_14_gram1011_run64_eq : (box36647_14_gram1011_run56.bind (run row36647Orientation.signs 8 0x5473438243725362321063a853973197749693a47694)) = box36647_14_gram1011_run64 := by decide +kernel

private def box36647_14_gram1011_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1011_run64.bind (run row36647Orientation.signs 3 0x547343824372))).map Grid.toRows)
private def box36647_14_gram1011_run72 : Option (Grid 11) := box36647_14_gram1011_run72Rows.map Grid.ofRows
private theorem box36647_14_gram1011_run72_eq : (box36647_14_gram1011_run64.bind (run row36647Orientation.signs 3 0x547343824372)) = box36647_14_gram1011_run72 := by decide +kernel

private theorem box36647_14_gram1011_run : box36647_14_gram1010_left.bind (run row36647Orientation.signs 75 0x5473438243725362321063a853973197749693a47694a38471547482438293724372a34287323240749643827691425140513240312043a8a385216561847154534250424051854182a6749642a586a495a481a4a96450427691a475a7657154a791769142a67496a254825491547154769142517496216595a4a964915471547691a4967465769495846184986495648654915495a1) = box36647_14_gram1011_run72 :=
  run_from_eq row36647Orientation.signs 8 67 0x5473438243725362321063a853973197749693a47694a38471547482438293724372a34287323240749643827691425140513240312043a8a385216561847154534250424051854182a6749642a586a495a481a4a96450427691a475a7657154a791769142a67496a254825491547154769142517496216595a4a964915471547691a4967465769495846184986495648654915495a1 box36647_14_gram1011_run0_eq (run_from_eq row36647Orientation.signs 8 59 0x5473438243725362321063a853973197749693a47694a38471547482438293724372a34287323240749643827691425140513240312043a8a385216561847154534250424051854182a6749642a586a495a481a4a96450427691a475a7657154a791769142a67496a254825491547154769142517496216595a4a964915471547691a4967465 box36647_14_gram1011_run8_eq (run_from_eq row36647Orientation.signs 8 51 0x5473438243725362321063a853973197749693a47694a38471547482438293724372a34287323240749643827691425140513240312043a8a385216561847154534250424051854182a6749642a586a495a481a4a96450427691a475a7657154a791769142a67496a254825491547154769142517496 box36647_14_gram1011_run16_eq (run_from_eq row36647Orientation.signs 8 43 0x5473438243725362321063a853973197749693a47694a38471547482438293724372a34287323240749643827691425140513240312043a8a385216561847154534250424051854182a6749642a586a495a481a4a96450427691a475a7657154a791769142a6 box36647_14_gram1011_run24_eq (run_from_eq row36647Orientation.signs 8 35 0x5473438243725362321063a853973197749693a47694a38471547482438293724372a34287323240749643827691425140513240312043a8a385216561847154534250424051854182a6749642a586a495a481a4a964 box36647_14_gram1011_run32_eq (run_from_eq row36647Orientation.signs 8 27 0x5473438243725362321063a853973197749693a47694a38471547482438293724372a34287323240749643827691425140513240312043a8a385216561847154534250424051 box36647_14_gram1011_run40_eq (run_from_eq row36647Orientation.signs 8 19 0x5473438243725362321063a853973197749693a47694a38471547482438293724372a342873232407496438276914251405132403120 box36647_14_gram1011_run48_eq (run_from_eq row36647Orientation.signs 8 11 0x5473438243725362321063a853973197749693a47694a38471547482438293724372a3428732 box36647_14_gram1011_run56_eq (run_from_eq row36647Orientation.signs 8 3 0x5473438243725362321063a853973197749693a47694 box36647_14_gram1011_run64_eq (box36647_14_gram1011_run72_eq)))))))))

def box36647_14_gram1011 : Tree 11 := .close 75 0x5473438243725362321063a853973197749693a47694a38471547482438293724372a34287323240749643827691425140513240312043a8a385216561847154534250424051854182a6749642a586a495a481a4a96450427691a475a7657154a791769142a67496a254825491547154769142517496216595a4a964915471547691a4967465769495846184986495648654915495a1
private theorem box36647_14_gram1011_checked : box36647_14_gram1011.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram1010_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram1011_run (by decide +kernel)

private def box36647_14_gram1012_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1010_right.bind (run row36647Orientation.signs 8 0x9154715495a674967691a96171547496a791769191547154405195a67496618450427691a961425181a942a621657694618498649564))).map Grid.toRows)
private def box36647_14_gram1012_run0 : Option (Grid 11) := box36647_14_gram1012_run0Rows.map Grid.ofRows
private theorem box36647_14_gram1012_run0_eq : (box36647_14_gram1010_right.bind (run row36647Orientation.signs 8 0x9154715495a674967691a96171547496a791769191547154405195a67496618450427691a961425181a942a621657694618498649564)) = box36647_14_gram1012_run0 := by decide +kernel

private def box36647_14_gram1012_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1012_run0.bind (run row36647Orientation.signs 8 0x9154715495a674967691a96171547496a791769191547154405195a67496618450427691a961))).map Grid.toRows)
private def box36647_14_gram1012_run8 : Option (Grid 11) := box36647_14_gram1012_run8Rows.map Grid.ofRows
private theorem box36647_14_gram1012_run8_eq : (box36647_14_gram1012_run0.bind (run row36647Orientation.signs 8 0x9154715495a674967691a96171547496a791769191547154405195a67496618450427691a961)) = box36647_14_gram1012_run8 := by decide +kernel

private def box36647_14_gram1012_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1012_run8.bind (run row36647Orientation.signs 8 0x9154715495a674967691a96171547496a79176919154))).map Grid.toRows)
private def box36647_14_gram1012_run16 : Option (Grid 11) := box36647_14_gram1012_run16Rows.map Grid.ofRows
private theorem box36647_14_gram1012_run16_eq : (box36647_14_gram1012_run8.bind (run row36647Orientation.signs 8 0x9154715495a674967691a96171547496a79176919154)) = box36647_14_gram1012_run16 := by decide +kernel

private def box36647_14_gram1012_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1012_run16.bind (run row36647Orientation.signs 3 0x9154715495a6))).map Grid.toRows)
private def box36647_14_gram1012_run24 : Option (Grid 11) := box36647_14_gram1012_run24Rows.map Grid.ofRows
private theorem box36647_14_gram1012_run24_eq : (box36647_14_gram1012_run16.bind (run row36647Orientation.signs 3 0x9154715495a6)) = box36647_14_gram1012_run24 := by decide +kernel

private theorem box36647_14_gram1012_run : box36647_14_gram1010_right.bind (run row36647Orientation.signs 27 0x9154715495a674967691a96171547496a791769191547154405195a67496618450427691a961425181a942a621657694618498649564) = box36647_14_gram1012_run24 :=
  run_from_eq row36647Orientation.signs 8 19 0x9154715495a674967691a96171547496a791769191547154405195a67496618450427691a961425181a942a621657694618498649564 box36647_14_gram1012_run0_eq (run_from_eq row36647Orientation.signs 8 11 0x9154715495a674967691a96171547496a791769191547154405195a67496618450427691a961 box36647_14_gram1012_run8_eq (run_from_eq row36647Orientation.signs 8 3 0x9154715495a674967691a96171547496a79176919154 box36647_14_gram1012_run16_eq (box36647_14_gram1012_run24_eq)))

private def box36647_14_gram1012_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1012_run24 0 0 5 6 (65054350993799) false).map Grid.toRows)
private def box36647_14_gram1012_left : Option (Grid 11) := box36647_14_gram1012_leftRows.map Grid.ofRows
private theorem box36647_14_gram1012_left_eq : splitChild? row36647Orientation.signs box36647_14_gram1012_run24 0 0 5 6 (65054350993799) false = box36647_14_gram1012_left := by decide +kernel

private def box36647_14_gram1012_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1012_run24 0 0 5 6 (65054350993799) true).map Grid.toRows)
private def box36647_14_gram1012_right : Option (Grid 11) := box36647_14_gram1012_rightRows.map Grid.ofRows
private theorem box36647_14_gram1012_right_eq : splitChild? row36647Orientation.signs box36647_14_gram1012_run24 0 0 5 6 (65054350993799) true = box36647_14_gram1012_right := by decide +kernel

private def box36647_14_gram1013_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1012_left.bind (run row36647Orientation.signs 8 0x9843938243829872937243728732823032103176638571658073749263727042769185413120321082a981a992a65376317672a5a7658765716563727691a96185413240431072a5a765716592a491547492769142513270312092a6a265426571652165956461546152534270427691))).map Grid.toRows)
private def box36647_14_gram1013_run0 : Option (Grid 11) := box36647_14_gram1013_run0Rows.map Grid.ofRows
private theorem box36647_14_gram1013_run0_eq : (box36647_14_gram1012_left.bind (run row36647Orientation.signs 8 0x9843938243829872937243728732823032103176638571658073749263727042769185413120321082a981a992a65376317672a5a7658765716563727691a96185413240431072a5a765716592a491547492769142513270312092a6a265426571652165956461546152534270427691)) = box36647_14_gram1013_run0 := by decide +kernel

private def box36647_14_gram1013_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1013_run0.bind (run row36647Orientation.signs 8 0x9843938243829872937243728732823032103176638571658073749263727042769185413120321082a981a992a65376317672a5a7658765716563727691a96185413240431072a5a765716592a491547492769142513270312092a6a2654265))).map Grid.toRows)
private def box36647_14_gram1013_run8 : Option (Grid 11) := box36647_14_gram1013_run8Rows.map Grid.ofRows
private theorem box36647_14_gram1013_run8_eq : (box36647_14_gram1013_run0.bind (run row36647Orientation.signs 8 0x9843938243829872937243728732823032103176638571658073749263727042769185413120321082a981a992a65376317672a5a7658765716563727691a96185413240431072a5a765716592a491547492769142513270312092a6a2654265)) = box36647_14_gram1013_run8 := by decide +kernel

private def box36647_14_gram1013_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1013_run8.bind (run row36647Orientation.signs 8 0x9843938243829872937243728732823032103176638571658073749263727042769185413120321082a981a992a65376317672a5a7658765716563727691a96185413240431072a5a765716592a49154))).map Grid.toRows)
private def box36647_14_gram1013_run16 : Option (Grid 11) := box36647_14_gram1013_run16Rows.map Grid.ofRows
private theorem box36647_14_gram1013_run16_eq : (box36647_14_gram1013_run8.bind (run row36647Orientation.signs 8 0x9843938243829872937243728732823032103176638571658073749263727042769185413120321082a981a992a65376317672a5a7658765716563727691a96185413240431072a5a765716592a49154)) = box36647_14_gram1013_run16 := by decide +kernel

private def box36647_14_gram1013_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1013_run16.bind (run row36647Orientation.signs 8 0x9843938243829872937243728732823032103176638571658073749263727042769185413120321082a981a992a65376317672a5a7658765716563727691a961))).map Grid.toRows)
private def box36647_14_gram1013_run24 : Option (Grid 11) := box36647_14_gram1013_run24Rows.map Grid.ofRows
private theorem box36647_14_gram1013_run24_eq : (box36647_14_gram1013_run16.bind (run row36647Orientation.signs 8 0x9843938243829872937243728732823032103176638571658073749263727042769185413120321082a981a992a65376317672a5a7658765716563727691a961)) = box36647_14_gram1013_run24 := by decide +kernel

private def box36647_14_gram1013_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1013_run24.bind (run row36647Orientation.signs 8 0x9843938243829872937243728732823032103176638571658073749263727042769185413120321082a981a992a65376))).map Grid.toRows)
private def box36647_14_gram1013_run32 : Option (Grid 11) := box36647_14_gram1013_run32Rows.map Grid.ofRows
private theorem box36647_14_gram1013_run32_eq : (box36647_14_gram1013_run24.bind (run row36647Orientation.signs 8 0x9843938243829872937243728732823032103176638571658073749263727042769185413120321082a981a992a65376)) = box36647_14_gram1013_run32 := by decide +kernel

private def box36647_14_gram1013_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1013_run32.bind (run row36647Orientation.signs 8 0x9843938243829872937243728732823032103176638571658073749263727042))).map Grid.toRows)
private def box36647_14_gram1013_run40 : Option (Grid 11) := box36647_14_gram1013_run40Rows.map Grid.ofRows
private theorem box36647_14_gram1013_run40_eq : (box36647_14_gram1013_run32.bind (run row36647Orientation.signs 8 0x9843938243829872937243728732823032103176638571658073749263727042)) = box36647_14_gram1013_run40 := by decide +kernel

private def box36647_14_gram1013_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1013_run40.bind (run row36647Orientation.signs 8 0x98439382438298729372437287328230))).map Grid.toRows)
private def box36647_14_gram1013_run48 : Option (Grid 11) := box36647_14_gram1013_run48Rows.map Grid.ofRows
private theorem box36647_14_gram1013_run48_eq : (box36647_14_gram1013_run40.bind (run row36647Orientation.signs 8 0x98439382438298729372437287328230)) = box36647_14_gram1013_run48 := by decide +kernel

private theorem box36647_14_gram1013_run : box36647_14_gram1012_left.bind (run row36647Orientation.signs 56 0x9843938243829872937243728732823032103176638571658073749263727042769185413120321082a981a992a65376317672a5a7658765716563727691a96185413240431072a5a765716592a491547492769142513270312092a6a265426571652165956461546152534270427691) = box36647_14_gram1013_run48 :=
  run_from_eq row36647Orientation.signs 8 48 0x9843938243829872937243728732823032103176638571658073749263727042769185413120321082a981a992a65376317672a5a7658765716563727691a96185413240431072a5a765716592a491547492769142513270312092a6a265426571652165956461546152534270427691 box36647_14_gram1013_run0_eq (run_from_eq row36647Orientation.signs 8 40 0x9843938243829872937243728732823032103176638571658073749263727042769185413120321082a981a992a65376317672a5a7658765716563727691a96185413240431072a5a765716592a491547492769142513270312092a6a2654265 box36647_14_gram1013_run8_eq (run_from_eq row36647Orientation.signs 8 32 0x9843938243829872937243728732823032103176638571658073749263727042769185413120321082a981a992a65376317672a5a7658765716563727691a96185413240431072a5a765716592a49154 box36647_14_gram1013_run16_eq (run_from_eq row36647Orientation.signs 8 24 0x9843938243829872937243728732823032103176638571658073749263727042769185413120321082a981a992a65376317672a5a7658765716563727691a961 box36647_14_gram1013_run24_eq (run_from_eq row36647Orientation.signs 8 16 0x9843938243829872937243728732823032103176638571658073749263727042769185413120321082a981a992a65376 box36647_14_gram1013_run32_eq (run_from_eq row36647Orientation.signs 8 8 0x9843938243829872937243728732823032103176638571658073749263727042 box36647_14_gram1013_run40_eq (box36647_14_gram1013_run48_eq))))))

def box36647_14_gram1013 : Tree 11 := .close 56 0x9843938243829872937243728732823032103176638571658073749263727042769185413120321082a981a992a65376317672a5a7658765716563727691a96185413240431072a5a765716592a491547492769142513270312092a6a265426571652165956461546152534270427691
private theorem box36647_14_gram1013_checked : box36647_14_gram1013.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram1012_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram1013_run (by decide +kernel)

private def box36647_14_gram1014_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1012_right.bind (run row36647Orientation.signs 8 0x4396937676857694639463847482438293726372437287328541324081a992a6749643827691a9614051324091547154749243725042425192a682a642a672a5a765a4657465a2652165956486546152))).map Grid.toRows)
private def box36647_14_gram1014_run0 : Option (Grid 11) := box36647_14_gram1014_run0Rows.map Grid.ofRows
private theorem box36647_14_gram1014_run0_eq : (box36647_14_gram1012_right.bind (run row36647Orientation.signs 8 0x4396937676857694639463847482438293726372437287328541324081a992a6749643827691a9614051324091547154749243725042425192a682a642a672a5a765a4657465a2652165956486546152)) = box36647_14_gram1014_run0 := by decide +kernel

private def box36647_14_gram1014_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1014_run0.bind (run row36647Orientation.signs 8 0x4396937676857694639463847482438293726372437287328541324081a992a6749643827691a9614051324091547154749243725042425192a682a642a672a5))).map Grid.toRows)
private def box36647_14_gram1014_run8 : Option (Grid 11) := box36647_14_gram1014_run8Rows.map Grid.ofRows
private theorem box36647_14_gram1014_run8_eq : (box36647_14_gram1014_run0.bind (run row36647Orientation.signs 8 0x4396937676857694639463847482438293726372437287328541324081a992a6749643827691a9614051324091547154749243725042425192a682a642a672a5)) = box36647_14_gram1014_run8 := by decide +kernel

private def box36647_14_gram1014_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1014_run8.bind (run row36647Orientation.signs 8 0x4396937676857694639463847482438293726372437287328541324081a992a6749643827691a9614051324091547154))).map Grid.toRows)
private def box36647_14_gram1014_run16 : Option (Grid 11) := box36647_14_gram1014_run16Rows.map Grid.ofRows
private theorem box36647_14_gram1014_run16_eq : (box36647_14_gram1014_run8.bind (run row36647Orientation.signs 8 0x4396937676857694639463847482438293726372437287328541324081a992a6749643827691a9614051324091547154)) = box36647_14_gram1014_run16 := by decide +kernel

private def box36647_14_gram1014_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1014_run16.bind (run row36647Orientation.signs 8 0x4396937676857694639463847482438293726372437287328541324081a992a6))).map Grid.toRows)
private def box36647_14_gram1014_run24 : Option (Grid 11) := box36647_14_gram1014_run24Rows.map Grid.ofRows
private theorem box36647_14_gram1014_run24_eq : (box36647_14_gram1014_run16.bind (run row36647Orientation.signs 8 0x4396937676857694639463847482438293726372437287328541324081a992a6)) = box36647_14_gram1014_run24 := by decide +kernel

private def box36647_14_gram1014_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1014_run24.bind (run row36647Orientation.signs 8 0x43969376768576946394638474824382))).map Grid.toRows)
private def box36647_14_gram1014_run32 : Option (Grid 11) := box36647_14_gram1014_run32Rows.map Grid.ofRows
private theorem box36647_14_gram1014_run32_eq : (box36647_14_gram1014_run24.bind (run row36647Orientation.signs 8 0x43969376768576946394638474824382)) = box36647_14_gram1014_run32 := by decide +kernel

private theorem box36647_14_gram1014_run : box36647_14_gram1012_right.bind (run row36647Orientation.signs 40 0x4396937676857694639463847482438293726372437287328541324081a992a6749643827691a9614051324091547154749243725042425192a682a642a672a5a765a4657465a2652165956486546152) = box36647_14_gram1014_run32 :=
  run_from_eq row36647Orientation.signs 8 32 0x4396937676857694639463847482438293726372437287328541324081a992a6749643827691a9614051324091547154749243725042425192a682a642a672a5a765a4657465a2652165956486546152 box36647_14_gram1014_run0_eq (run_from_eq row36647Orientation.signs 8 24 0x4396937676857694639463847482438293726372437287328541324081a992a6749643827691a9614051324091547154749243725042425192a682a642a672a5 box36647_14_gram1014_run8_eq (run_from_eq row36647Orientation.signs 8 16 0x4396937676857694639463847482438293726372437287328541324081a992a6749643827691a9614051324091547154 box36647_14_gram1014_run16_eq (run_from_eq row36647Orientation.signs 8 8 0x4396937676857694639463847482438293726372437287328541324081a992a6 box36647_14_gram1014_run24_eq (box36647_14_gram1014_run32_eq))))

def box36647_14_gram1014 : Tree 11 := .close 40 0x4396937676857694639463847482438293726372437287328541324081a992a6749643827691a9614051324091547154749243725042425192a682a642a672a5a765a4657465a2652165956486546152
private theorem box36647_14_gram1014_checked : box36647_14_gram1014.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram1012_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram1014_run (by decide +kernel)

def box36647_14_gram1012 : Tree 11 := .split 27 0x9154715495a674967691a96171547496a791769191547154405195a67496618450427691a961425181a942a621657694618498649564 5 6 (65054350993799) box36647_14_gram1013 box36647_14_gram1014
private theorem box36647_14_gram1012_checked : box36647_14_gram1012.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram1010_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram1012_run box36647_14_gram1012_left_eq box36647_14_gram1012_right_eq box36647_14_gram1013_checked box36647_14_gram1014_checked

def box36647_14_gram1010 : Tree 11 := .split 36 0x81a995a6915495a1a96195a66184915495a1a96181a96184915481a995a6a9616184915481a995a6a961615221a661847154615281a921a992a6746591a4a964956486548154a451 4 6 (-188337404563329) box36647_14_gram1011 box36647_14_gram1012
private theorem box36647_14_gram1010_checked : box36647_14_gram1010.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram1000_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram1010_run box36647_14_gram1010_left_eq box36647_14_gram1010_right_eq box36647_14_gram1011_checked box36647_14_gram1012_checked

def box36647_14_gram1000 : Tree 11 := .split 1 0xa265 4 5 (139024183135517) box36647_14_gram1001 box36647_14_gram1010
theorem box36647_14_gram1000_checked : box36647_14_gram1000.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram999_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram1000_run box36647_14_gram1000_left_eq box36647_14_gram1000_right_eq box36647_14_gram1001_checked box36647_14_gram1010_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
