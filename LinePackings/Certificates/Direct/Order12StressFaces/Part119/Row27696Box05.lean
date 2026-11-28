module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27696Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27696Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27696 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27696_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27696Pattern row27696Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box27696_5_start : Option (Grid 12) := box27696_5_startRows.map Grid.ofRows
private theorem box27696_5_start_eq : (some (angleStart row27696Pattern row27696Cuts (206004498580110, 206373934487043))) = box27696_5_start := by decide +kernel

private def box27696_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_5_start.bind (run row27696Orientation.signs 9 0xb586b386a695739561839863856376818531))).map Grid.toRows)
private def box27696_5_gram0_run0 : Option (Grid 12) := box27696_5_gram0_run0Rows.map Grid.ofRows
private theorem box27696_5_gram0_run0_eq : (box27696_5_start.bind (run row27696Orientation.signs 9 0xb586b386a695739561839863856376818531)) = box27696_5_gram0_run0 := by decide +kernel

private theorem box27696_5_gram0_run : box27696_5_start.bind (run row27696Orientation.signs 9 0xb586b386a695739561839863856376818531) = box27696_5_gram0_run0 :=
  box27696_5_gram0_run0_eq

private def box27696_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_5_gram0_run0 0 0 7 11 (-113219021286511) false).map Grid.toRows)
private def box27696_5_gram0_left : Option (Grid 12) := box27696_5_gram0_leftRows.map Grid.ofRows
private theorem box27696_5_gram0_left_eq : splitChild? row27696Orientation.signs box27696_5_gram0_run0 0 0 7 11 (-113219021286511) false = box27696_5_gram0_left := by decide +kernel

private def box27696_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_5_gram0_run0 0 0 7 11 (-113219021286511) true).map Grid.toRows)
private def box27696_5_gram0_right : Option (Grid 12) := box27696_5_gram0_rightRows.map Grid.ofRows
private theorem box27696_5_gram0_right_eq : splitChild? row27696Orientation.signs box27696_5_gram0_run0 0 0 7 11 (-113219021286511) true = box27696_5_gram0_right := by decide +kernel

private def box27696_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_5_gram0_left.bind (run row27696Orientation.signs 24 0xa985985385a9a8b7b79698739753765375ba73b885a7b397b587b796975375ba73b885a7b365b59375bab397b79676b2))).map Grid.toRows)
private def box27696_5_gram1_run0 : Option (Grid 12) := box27696_5_gram1_run0Rows.map Grid.ofRows
private theorem box27696_5_gram1_run0_eq : (box27696_5_gram0_left.bind (run row27696Orientation.signs 24 0xa985985385a9a8b7b79698739753765375ba73b885a7b397b587b796975375ba73b885a7b365b59375bab397b79676b2)) = box27696_5_gram1_run0 := by decide +kernel

private theorem box27696_5_gram1_run : box27696_5_gram0_left.bind (run row27696Orientation.signs 24 0xa985985385a9a8b7b79698739753765375ba73b885a7b397b587b796975375ba73b885a7b365b59375bab397b79676b2) = box27696_5_gram1_run0 :=
  box27696_5_gram1_run0_eq

def box27696_5_gram1 : Tree 12 := .close 24 0xa985985385a9a8b7b79698739753765375ba73b885a7b397b587b796975375ba73b885a7b365b59375bab397b79676b2
private theorem box27696_5_gram1_checked : box27696_5_gram1.checkToFrom row27696Orientation.signs (fun _ => false) box27696_5_gram0_left = true :=
  Tree.checkToFrom_close_eq box27696_5_gram1_run (by decide +kernel)

private def box27696_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_5_gram0_right.bind (run row27696Orientation.signs 1 0xa8b7))).map Grid.toRows)
private def box27696_5_gram2_run0 : Option (Grid 12) := box27696_5_gram2_run0Rows.map Grid.ofRows
private theorem box27696_5_gram2_run0_eq : (box27696_5_gram0_right.bind (run row27696Orientation.signs 1 0xa8b7)) = box27696_5_gram2_run0 := by decide +kernel

private theorem box27696_5_gram2_run : box27696_5_gram0_right.bind (run row27696Orientation.signs 1 0xa8b7) = box27696_5_gram2_run0 :=
  box27696_5_gram2_run0_eq

private def box27696_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_5_gram2_run0 0 0 6 7 (99960511574775) false).map Grid.toRows)
private def box27696_5_gram2_left : Option (Grid 12) := box27696_5_gram2_leftRows.map Grid.ofRows
private theorem box27696_5_gram2_left_eq : splitChild? row27696Orientation.signs box27696_5_gram2_run0 0 0 6 7 (99960511574775) false = box27696_5_gram2_left := by decide +kernel

private def box27696_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_5_gram2_run0 0 0 6 7 (99960511574775) true).map Grid.toRows)
private def box27696_5_gram2_right : Option (Grid 12) := box27696_5_gram2_rightRows.map Grid.ofRows
private theorem box27696_5_gram2_right_eq : splitChild? row27696Orientation.signs box27696_5_gram2_run0 0 0 6 7 (99960511574775) true = box27696_5_gram2_right := by decide +kernel

private def box27696_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_5_gram2_left.bind (run row27696Orientation.signs 1 0x7386))).map Grid.toRows)
private def box27696_5_gram3_run0 : Option (Grid 12) := box27696_5_gram3_run0Rows.map Grid.ofRows
private theorem box27696_5_gram3_run0_eq : (box27696_5_gram2_left.bind (run row27696Orientation.signs 1 0x7386)) = box27696_5_gram3_run0 := by decide +kernel

private theorem box27696_5_gram3_run : box27696_5_gram2_left.bind (run row27696Orientation.signs 1 0x7386) = box27696_5_gram3_run0 :=
  box27696_5_gram3_run0_eq

private def box27696_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_5_gram3_run0 0 0 7 11 (-66641564686245) false).map Grid.toRows)
private def box27696_5_gram3_left : Option (Grid 12) := box27696_5_gram3_leftRows.map Grid.ofRows
private theorem box27696_5_gram3_left_eq : splitChild? row27696Orientation.signs box27696_5_gram3_run0 0 0 7 11 (-66641564686245) false = box27696_5_gram3_left := by decide +kernel

private def box27696_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_5_gram3_run0 0 0 7 11 (-66641564686245) true).map Grid.toRows)
private def box27696_5_gram3_right : Option (Grid 12) := box27696_5_gram3_rightRows.map Grid.ofRows
private theorem box27696_5_gram3_right_eq : splitChild? row27696Orientation.signs box27696_5_gram3_run0 0 0 7 11 (-66641564686245) true = box27696_5_gram3_right := by decide +kernel

private def box27696_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_5_gram3_left.bind (run row27696Orientation.signs 2 0x75baa8b7))).map Grid.toRows)
private def box27696_5_gram4_run0 : Option (Grid 12) := box27696_5_gram4_run0Rows.map Grid.ofRows
private theorem box27696_5_gram4_run0_eq : (box27696_5_gram3_left.bind (run row27696Orientation.signs 2 0x75baa8b7)) = box27696_5_gram4_run0 := by decide +kernel

private theorem box27696_5_gram4_run : box27696_5_gram3_left.bind (run row27696Orientation.signs 2 0x75baa8b7) = box27696_5_gram4_run0 :=
  box27696_5_gram4_run0_eq

private def box27696_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_5_gram4_run0 0 0 6 7 (60012309830376) false).map Grid.toRows)
private def box27696_5_gram4_left : Option (Grid 12) := box27696_5_gram4_leftRows.map Grid.ofRows
private theorem box27696_5_gram4_left_eq : splitChild? row27696Orientation.signs box27696_5_gram4_run0 0 0 6 7 (60012309830376) false = box27696_5_gram4_left := by decide +kernel

private def box27696_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_5_gram4_run0 0 0 6 7 (60012309830376) true).map Grid.toRows)
private def box27696_5_gram4_right : Option (Grid 12) := box27696_5_gram4_rightRows.map Grid.ofRows
private theorem box27696_5_gram4_right_eq : splitChild? row27696Orientation.signs box27696_5_gram4_run0 0 0 6 7 (60012309830376) true = box27696_5_gram4_right := by decide +kernel

private def box27696_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_5_gram4_left.bind (run row27696Orientation.signs 32 0x538773a67386a37676a563a57385a675a365736575a3a67385637563a653865385baa3b8b5a773865376a8956375a36576a375a3b593a67385639853a653865385ba63a9a3b8b5a7a9b695b65386a865a36575a3b593a673a65385baa3b8b5a795b6b576a865a365a673a65385ba75bab5a7a395a36575a3b5937563a3b8a6877386b376))).map Grid.toRows)
private def box27696_5_gram5_run0 : Option (Grid 12) := box27696_5_gram5_run0Rows.map Grid.ofRows
private theorem box27696_5_gram5_run0_eq : (box27696_5_gram4_left.bind (run row27696Orientation.signs 32 0x538773a67386a37676a563a57385a675a365736575a3a67385637563a653865385baa3b8b5a773865376a8956375a36576a375a3b593a67385639853a653865385ba63a9a3b8b5a7a9b695b65386a865a36575a3b593a673a65385baa3b8b5a795b6b576a865a365a673a65385ba75bab5a7a395a36575a3b5937563a3b8a6877386b376)) = box27696_5_gram5_run0 := by decide +kernel

private def box27696_5_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_5_gram5_run0.bind (run row27696Orientation.signs 32 0x538773a67386a37676a563a57385a675a365736575a3a67385637563a653865385baa3b8b5a773865376a8956375a36576a375a3b593a67385639853a653865385ba63a9))).map Grid.toRows)
private def box27696_5_gram5_run32 : Option (Grid 12) := box27696_5_gram5_run32Rows.map Grid.ofRows
private theorem box27696_5_gram5_run32_eq : (box27696_5_gram5_run0.bind (run row27696Orientation.signs 32 0x538773a67386a37676a563a57385a675a365736575a3a67385637563a653865385baa3b8b5a773865376a8956375a36576a375a3b593a67385639853a653865385ba63a9)) = box27696_5_gram5_run32 := by decide +kernel

private def box27696_5_gram5_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_5_gram5_run32.bind (run row27696Orientation.signs 2 0x538773a6))).map Grid.toRows)
private def box27696_5_gram5_run64 : Option (Grid 12) := box27696_5_gram5_run64Rows.map Grid.ofRows
private theorem box27696_5_gram5_run64_eq : (box27696_5_gram5_run32.bind (run row27696Orientation.signs 2 0x538773a6)) = box27696_5_gram5_run64 := by decide +kernel

private theorem box27696_5_gram5_run : box27696_5_gram4_left.bind (run row27696Orientation.signs 66 0x538773a67386a37676a563a57385a675a365736575a3a67385637563a653865385baa3b8b5a773865376a8956375a36576a375a3b593a67385639853a653865385ba63a9a3b8b5a7a9b695b65386a865a36575a3b593a673a65385baa3b8b5a795b6b576a865a365a673a65385ba75bab5a7a395a36575a3b5937563a3b8a6877386b376) = box27696_5_gram5_run64 :=
  run_from_eq row27696Orientation.signs 32 34 0x538773a67386a37676a563a57385a675a365736575a3a67385637563a653865385baa3b8b5a773865376a8956375a36576a375a3b593a67385639853a653865385ba63a9a3b8b5a7a9b695b65386a865a36575a3b593a673a65385baa3b8b5a795b6b576a865a365a673a65385ba75bab5a7a395a36575a3b5937563a3b8a6877386b376 box27696_5_gram5_run0_eq (run_from_eq row27696Orientation.signs 32 2 0x538773a67386a37676a563a57385a675a365736575a3a67385637563a653865385baa3b8b5a773865376a8956375a36576a375a3b593a67385639853a653865385ba63a9 box27696_5_gram5_run32_eq (box27696_5_gram5_run64_eq))

def box27696_5_gram5 : Tree 12 := .close 66 0x538773a67386a37676a563a57385a675a365736575a3a67385637563a653865385baa3b8b5a773865376a8956375a36576a375a3b593a67385639853a653865385ba63a9a3b8b5a7a9b695b65386a865a36575a3b593a673a65385baa3b8b5a795b6b576a865a365a673a65385ba75bab5a7a395a36575a3b5937563a3b8a6877386b376
private theorem box27696_5_gram5_checked : box27696_5_gram5.checkToFrom row27696Orientation.signs (fun _ => false) box27696_5_gram4_left = true :=
  Tree.checkToFrom_close_eq box27696_5_gram5_run (by decide +kernel)

private def box27696_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_5_gram4_right.bind (run row27696Orientation.signs 8 0xb365b593b365b593b365b593b365b576))).map Grid.toRows)
private def box27696_5_gram6_run0 : Option (Grid 12) := box27696_5_gram6_run0Rows.map Grid.ofRows
private theorem box27696_5_gram6_run0_eq : (box27696_5_gram4_right.bind (run row27696Orientation.signs 8 0xb365b593b365b593b365b593b365b576)) = box27696_5_gram6_run0 := by decide +kernel

private theorem box27696_5_gram6_run : box27696_5_gram4_right.bind (run row27696Orientation.signs 8 0xb365b593b365b593b365b593b365b576) = box27696_5_gram6_run0 :=
  box27696_5_gram6_run0_eq

private def box27696_5_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_5_gram6_run0 0 0 7 11 (-89930292986378) false).map Grid.toRows)
private def box27696_5_gram6_left : Option (Grid 12) := box27696_5_gram6_leftRows.map Grid.ofRows
private theorem box27696_5_gram6_left_eq : splitChild? row27696Orientation.signs box27696_5_gram6_run0 0 0 7 11 (-89930292986378) false = box27696_5_gram6_left := by decide +kernel

private def box27696_5_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_5_gram6_run0 0 0 7 11 (-89930292986378) true).map Grid.toRows)
private def box27696_5_gram6_right : Option (Grid 12) := box27696_5_gram6_rightRows.map Grid.ofRows
private theorem box27696_5_gram6_right_eq : splitChild? row27696Orientation.signs box27696_5_gram6_run0 0 0 7 11 (-89930292986378) true = box27696_5_gram6_right := by decide +kernel

private def box27696_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_5_gram6_left.bind (run row27696Orientation.signs 32 0x7062705160315031713075ba63a953a973b8b398b3a7a9b698a6b5969586a386a395638561857194709495a3a673a86385637563a95398539753a6538653765360727062603175ba63b985a963a953a973b8b3a7b587a9b698a6a38691a5a895a39563856185709495a3a6738563a95398539753a653865375ba85a953a973b8b3a85098b3a7b587a386a18698a5a895a3956185a3659853a65385ba75baa3b873b8a8b7a6b7b365b593))).map Grid.toRows)
private def box27696_5_gram7_run0 : Option (Grid 12) := box27696_5_gram7_run0Rows.map Grid.ofRows
private theorem box27696_5_gram7_run0_eq : (box27696_5_gram6_left.bind (run row27696Orientation.signs 32 0x7062705160315031713075ba63a953a973b8b398b3a7a9b698a6b5969586a386a395638561857194709495a3a673a86385637563a95398539753a6538653765360727062603175ba63b985a963a953a973b8b3a7b587a9b698a6a38691a5a895a39563856185709495a3a6738563a95398539753a653865375ba85a953a973b8b3a85098b3a7b587a386a18698a5a895a3956185a3659853a65385ba75baa3b873b8a8b7a6b7b365b593)) = box27696_5_gram7_run0 := by decide +kernel

private def box27696_5_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_5_gram7_run0.bind (run row27696Orientation.signs 32 0x7062705160315031713075ba63a953a973b8b398b3a7a9b698a6b5969586a386a395638561857194709495a3a673a86385637563a95398539753a6538653765360727062603175ba63b985a963a953a973b8b3a7b587a9b698a6a38691a5a895a39563856185709495a3))).map Grid.toRows)
private def box27696_5_gram7_run32 : Option (Grid 12) := box27696_5_gram7_run32Rows.map Grid.ofRows
private theorem box27696_5_gram7_run32_eq : (box27696_5_gram7_run0.bind (run row27696Orientation.signs 32 0x7062705160315031713075ba63a953a973b8b398b3a7a9b698a6b5969586a386a395638561857194709495a3a673a86385637563a95398539753a6538653765360727062603175ba63b985a963a953a973b8b3a7b587a9b698a6a38691a5a895a39563856185709495a3)) = box27696_5_gram7_run32 := by decide +kernel

private def box27696_5_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_5_gram7_run32.bind (run row27696Orientation.signs 21 0x7062705160315031713075ba63a953a973b8b398b3a7a9b698a6b5969586a386a3956385618571947094))).map Grid.toRows)
private def box27696_5_gram7_run64 : Option (Grid 12) := box27696_5_gram7_run64Rows.map Grid.ofRows
private theorem box27696_5_gram7_run64_eq : (box27696_5_gram7_run32.bind (run row27696Orientation.signs 21 0x7062705160315031713075ba63a953a973b8b398b3a7a9b698a6b5969586a386a3956385618571947094)) = box27696_5_gram7_run64 := by decide +kernel

private theorem box27696_5_gram7_run : box27696_5_gram6_left.bind (run row27696Orientation.signs 85 0x7062705160315031713075ba63a953a973b8b398b3a7a9b698a6b5969586a386a395638561857194709495a3a673a86385637563a95398539753a6538653765360727062603175ba63b985a963a953a973b8b3a7b587a9b698a6a38691a5a895a39563856185709495a3a6738563a95398539753a653865375ba85a953a973b8b3a85098b3a7b587a386a18698a5a895a3956185a3659853a65385ba75baa3b873b8a8b7a6b7b365b593) = box27696_5_gram7_run64 :=
  run_from_eq row27696Orientation.signs 32 53 0x7062705160315031713075ba63a953a973b8b398b3a7a9b698a6b5969586a386a395638561857194709495a3a673a86385637563a95398539753a6538653765360727062603175ba63b985a963a953a973b8b3a7b587a9b698a6a38691a5a895a39563856185709495a3a6738563a95398539753a653865375ba85a953a973b8b3a85098b3a7b587a386a18698a5a895a3956185a3659853a65385ba75baa3b873b8a8b7a6b7b365b593 box27696_5_gram7_run0_eq (run_from_eq row27696Orientation.signs 32 21 0x7062705160315031713075ba63a953a973b8b398b3a7a9b698a6b5969586a386a395638561857194709495a3a673a86385637563a95398539753a6538653765360727062603175ba63b985a963a953a973b8b3a7b587a9b698a6a38691a5a895a39563856185709495a3 box27696_5_gram7_run32_eq (box27696_5_gram7_run64_eq))

def box27696_5_gram7 : Tree 12 := .close 85 0x7062705160315031713075ba63a953a973b8b398b3a7a9b698a6b5969586a386a395638561857194709495a3a673a86385637563a95398539753a6538653765360727062603175ba63b985a963a953a973b8b3a7b587a9b698a6a38691a5a895a39563856185709495a3a6738563a95398539753a653865375ba85a953a973b8b3a85098b3a7b587a386a18698a5a895a3956185a3659853a65385ba75baa3b873b8a8b7a6b7b365b593
private theorem box27696_5_gram7_checked : box27696_5_gram7.checkToFrom row27696Orientation.signs (fun _ => false) box27696_5_gram6_left = true :=
  Tree.checkToFrom_close_eq box27696_5_gram7_run (by decide +kernel)

private def box27696_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_5_gram6_right.bind (run row27696Orientation.signs 12 0x32102130321032767385603121303210618585ba75baa8b7))).map Grid.toRows)
private def box27696_5_gram8_run0 : Option (Grid 12) := box27696_5_gram8_run0Rows.map Grid.ofRows
private theorem box27696_5_gram8_run0_eq : (box27696_5_gram6_right.bind (run row27696Orientation.signs 12 0x32102130321032767385603121303210618585ba75baa8b7)) = box27696_5_gram8_run0 := by decide +kernel

private theorem box27696_5_gram8_run : box27696_5_gram6_right.bind (run row27696Orientation.signs 12 0x32102130321032767385603121303210618585ba75baa8b7) = box27696_5_gram8_run0 :=
  box27696_5_gram8_run0_eq

private def box27696_5_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_5_gram8_run0 0 0 6 7 (79986410702575) false).map Grid.toRows)
private def box27696_5_gram8_left : Option (Grid 12) := box27696_5_gram8_leftRows.map Grid.ofRows
private theorem box27696_5_gram8_left_eq : splitChild? row27696Orientation.signs box27696_5_gram8_run0 0 0 6 7 (79986410702575) false = box27696_5_gram8_left := by decide +kernel

private def box27696_5_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_5_gram8_run0 0 0 6 7 (79986410702575) true).map Grid.toRows)
private def box27696_5_gram8_right : Option (Grid 12) := box27696_5_gram8_rightRows.map Grid.ofRows
private theorem box27696_5_gram8_right_eq : splitChild? row27696Orientation.signs box27696_5_gram8_run0 0 0 6 7 (79986410702575) true = box27696_5_gram8_right := by decide +kernel

private def box27696_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_5_gram8_left.bind (run row27696Orientation.signs 23 0x7062603161306185608370638072607285ba82b7b5a673867094a65382612130a3b8a6b786b7a68797b6b376b276))).map Grid.toRows)
private def box27696_5_gram9_run0 : Option (Grid 12) := box27696_5_gram9_run0Rows.map Grid.ofRows
private theorem box27696_5_gram9_run0_eq : (box27696_5_gram8_left.bind (run row27696Orientation.signs 23 0x7062603161306185608370638072607285ba82b7b5a673867094a65382612130a3b8a6b786b7a68797b6b376b276)) = box27696_5_gram9_run0 := by decide +kernel

private theorem box27696_5_gram9_run : box27696_5_gram8_left.bind (run row27696Orientation.signs 23 0x7062603161306185608370638072607285ba82b7b5a673867094a65382612130a3b8a6b786b7a68797b6b376b276) = box27696_5_gram9_run0 :=
  box27696_5_gram9_run0_eq

def box27696_5_gram9 : Tree 12 := .close 23 0x7062603161306185608370638072607285ba82b7b5a673867094a65382612130a3b8a6b786b7a68797b6b376b276
private theorem box27696_5_gram9_checked : box27696_5_gram9.checkToFrom row27696Orientation.signs (fun _ => false) box27696_5_gram8_left = true :=
  Tree.checkToFrom_close_eq box27696_5_gram9_run (by decide +kernel)

private def box27696_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_5_gram8_right.bind (run row27696Orientation.signs 32 0x9130907691a591746083a1b2b192716270628091903197402130321091a591746083a19260727162706280912130321092763276738591857094917460839853716280519740213085ba86b797b6b576b2763276b17650737062))).map Grid.toRows)
private def box27696_5_gram10_run0 : Option (Grid 12) := box27696_5_gram10_run0Rows.map Grid.ofRows
private theorem box27696_5_gram10_run0_eq : (box27696_5_gram8_right.bind (run row27696Orientation.signs 32 0x9130907691a591746083a1b2b192716270628091903197402130321091a591746083a19260727162706280912130321092763276738591857094917460839853716280519740213085ba86b797b6b576b2763276b17650737062)) = box27696_5_gram10_run0 := by decide +kernel

private def box27696_5_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_5_gram10_run0.bind (run row27696Orientation.signs 13 0x9130907691a591746083a1b2b192716270628091903197402130))).map Grid.toRows)
private def box27696_5_gram10_run32 : Option (Grid 12) := box27696_5_gram10_run32Rows.map Grid.ofRows
private theorem box27696_5_gram10_run32_eq : (box27696_5_gram10_run0.bind (run row27696Orientation.signs 13 0x9130907691a591746083a1b2b192716270628091903197402130)) = box27696_5_gram10_run32 := by decide +kernel

private theorem box27696_5_gram10_run : box27696_5_gram8_right.bind (run row27696Orientation.signs 45 0x9130907691a591746083a1b2b192716270628091903197402130321091a591746083a19260727162706280912130321092763276738591857094917460839853716280519740213085ba86b797b6b576b2763276b17650737062) = box27696_5_gram10_run32 :=
  run_from_eq row27696Orientation.signs 32 13 0x9130907691a591746083a1b2b192716270628091903197402130321091a591746083a19260727162706280912130321092763276738591857094917460839853716280519740213085ba86b797b6b576b2763276b17650737062 box27696_5_gram10_run0_eq (box27696_5_gram10_run32_eq)

def box27696_5_gram10 : Tree 12 := .close 45 0x9130907691a591746083a1b2b192716270628091903197402130321091a591746083a19260727162706280912130321092763276738591857094917460839853716280519740213085ba86b797b6b576b2763276b17650737062
private theorem box27696_5_gram10_checked : box27696_5_gram10.checkToFrom row27696Orientation.signs (fun _ => false) box27696_5_gram8_right = true :=
  Tree.checkToFrom_close_eq box27696_5_gram10_run (by decide +kernel)

def box27696_5_gram8 : Tree 12 := .split 12 0x32102130321032767385603121303210618585ba75baa8b7 6 7 (79986410702575) box27696_5_gram9 box27696_5_gram10
private theorem box27696_5_gram8_checked : box27696_5_gram8.checkToFrom row27696Orientation.signs (fun _ => false) box27696_5_gram6_right = true :=
  Tree.checkToFrom_split_eq box27696_5_gram8_run box27696_5_gram8_left_eq box27696_5_gram8_right_eq box27696_5_gram9_checked box27696_5_gram10_checked

def box27696_5_gram6 : Tree 12 := .split 8 0xb365b593b365b593b365b593b365b576 7 11 (-89930292986378) box27696_5_gram7 box27696_5_gram8
private theorem box27696_5_gram6_checked : box27696_5_gram6.checkToFrom row27696Orientation.signs (fun _ => false) box27696_5_gram4_right = true :=
  Tree.checkToFrom_split_eq box27696_5_gram6_run box27696_5_gram6_left_eq box27696_5_gram6_right_eq box27696_5_gram7_checked box27696_5_gram8_checked

def box27696_5_gram4 : Tree 12 := .split 2 0x75baa8b7 6 7 (60012309830376) box27696_5_gram5 box27696_5_gram6
private theorem box27696_5_gram4_checked : box27696_5_gram4.checkToFrom row27696Orientation.signs (fun _ => false) box27696_5_gram3_left = true :=
  Tree.checkToFrom_split_eq box27696_5_gram4_run box27696_5_gram4_left_eq box27696_5_gram4_right_eq box27696_5_gram5_checked box27696_5_gram6_checked

private def box27696_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_5_gram3_right.bind (run row27696Orientation.signs 32 0x10636042403142b064b742b743a7439564856083b073b07280726072706254816031403176ba85bab7a86498a8b7a4b782b784a743a773856185709475a3a673b0739853a653a3b8b7a8a8b7a4b797b6738576ba85bab7a8a8b775a3b593a653647275ba82baa4b8a3b8b7a8a8b742b7b376))).map Grid.toRows)
private def box27696_5_gram11_run0 : Option (Grid 12) := box27696_5_gram11_run0Rows.map Grid.ofRows
private theorem box27696_5_gram11_run0_eq : (box27696_5_gram3_right.bind (run row27696Orientation.signs 32 0x10636042403142b064b742b743a7439564856083b073b07280726072706254816031403176ba85bab7a86498a8b7a4b782b784a743a773856185709475a3a673b0739853a653a3b8b7a8a8b7a4b797b6738576ba85bab7a8a8b775a3b593a653647275ba82baa4b8a3b8b7a8a8b742b7b376)) = box27696_5_gram11_run0 := by decide +kernel

private def box27696_5_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_5_gram11_run0.bind (run row27696Orientation.signs 25 0x10636042403142b064b742b743a7439564856083b073b07280726072706254816031403176ba85bab7a86498a8b7a4b782b7))).map Grid.toRows)
private def box27696_5_gram11_run32 : Option (Grid 12) := box27696_5_gram11_run32Rows.map Grid.ofRows
private theorem box27696_5_gram11_run32_eq : (box27696_5_gram11_run0.bind (run row27696Orientation.signs 25 0x10636042403142b064b742b743a7439564856083b073b07280726072706254816031403176ba85bab7a86498a8b7a4b782b7)) = box27696_5_gram11_run32 := by decide +kernel

private theorem box27696_5_gram11_run : box27696_5_gram3_right.bind (run row27696Orientation.signs 57 0x10636042403142b064b742b743a7439564856083b073b07280726072706254816031403176ba85bab7a86498a8b7a4b782b784a743a773856185709475a3a673b0739853a653a3b8b7a8a8b7a4b797b6738576ba85bab7a8a8b775a3b593a653647275ba82baa4b8a3b8b7a8a8b742b7b376) = box27696_5_gram11_run32 :=
  run_from_eq row27696Orientation.signs 32 25 0x10636042403142b064b742b743a7439564856083b073b07280726072706254816031403176ba85bab7a86498a8b7a4b782b784a743a773856185709475a3a673b0739853a653a3b8b7a8a8b7a4b797b6738576ba85bab7a8a8b775a3b593a653647275ba82baa4b8a3b8b7a8a8b742b7b376 box27696_5_gram11_run0_eq (box27696_5_gram11_run32_eq)

def box27696_5_gram11 : Tree 12 := .close 57 0x10636042403142b064b742b743a7439564856083b073b07280726072706254816031403176ba85bab7a86498a8b7a4b782b784a743a773856185709475a3a673b0739853a653a3b8b7a8a8b7a4b797b6738576ba85bab7a8a8b775a3b593a653647275ba82baa4b8a3b8b7a8a8b742b7b376
private theorem box27696_5_gram11_checked : box27696_5_gram11.checkToFrom row27696Orientation.signs (fun _ => false) box27696_5_gram3_right = true :=
  Tree.checkToFrom_close_eq box27696_5_gram11_run (by decide +kernel)

def box27696_5_gram3 : Tree 12 := .split 1 0x7386 7 11 (-66641564686245) box27696_5_gram4 box27696_5_gram11
private theorem box27696_5_gram3_checked : box27696_5_gram3.checkToFrom row27696Orientation.signs (fun _ => false) box27696_5_gram2_left = true :=
  Tree.checkToFrom_split_eq box27696_5_gram3_run box27696_5_gram3_left_eq box27696_5_gram3_right_eq box27696_5_gram4_checked box27696_5_gram11_checked

private def box27696_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_5_gram2_right.bind (run row27696Orientation.signs 23 0x85ba97a3a863a653a3b8a895a395b365a365b5939853a65385baa3b8b365b593b365b593b3657186b5767563a672))).map Grid.toRows)
private def box27696_5_gram12_run0 : Option (Grid 12) := box27696_5_gram12_run0Rows.map Grid.ofRows
private theorem box27696_5_gram12_run0_eq : (box27696_5_gram2_right.bind (run row27696Orientation.signs 23 0x85ba97a3a863a653a3b8a895a395b365a365b5939853a65385baa3b8b365b593b365b593b3657186b5767563a672)) = box27696_5_gram12_run0 := by decide +kernel

private theorem box27696_5_gram12_run : box27696_5_gram2_right.bind (run row27696Orientation.signs 23 0x85ba97a3a863a653a3b8a895a395b365a365b5939853a65385baa3b8b365b593b365b593b3657186b5767563a672) = box27696_5_gram12_run0 :=
  box27696_5_gram12_run0_eq

private def box27696_5_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_5_gram12_run0 0 0 7 11 (-66641564686245) false).map Grid.toRows)
private def box27696_5_gram12_left : Option (Grid 12) := box27696_5_gram12_leftRows.map Grid.ofRows
private theorem box27696_5_gram12_left_eq : splitChild? row27696Orientation.signs box27696_5_gram12_run0 0 0 7 11 (-66641564686245) false = box27696_5_gram12_left := by decide +kernel

private def box27696_5_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_5_gram12_run0 0 0 7 11 (-66641564686245) true).map Grid.toRows)
private def box27696_5_gram12_right : Option (Grid 12) := box27696_5_gram12_rightRows.map Grid.ofRows
private theorem box27696_5_gram12_right_eq : splitChild? row27696Orientation.signs box27696_5_gram12_run0 0 0 7 11 (-66641564686245) true = box27696_5_gram12_right := by decide +kernel

private def box27696_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_5_gram12_left.bind (run row27696Orientation.signs 32 0x32a992767685618597402130321085ba32a9a3b89276a8957685608398537062805197402130321085baa8956083985370628051213085baa895a39560839853805185ba95b6b576a8957685b365507398537062603185ba75ba73b895b6b57676856185))).map Grid.toRows)
private def box27696_5_gram13_run0 : Option (Grid 12) := box27696_5_gram13_run0Rows.map Grid.ofRows
private theorem box27696_5_gram13_run0_eq : (box27696_5_gram12_left.bind (run row27696Orientation.signs 32 0x32a992767685618597402130321085ba32a9a3b89276a8957685608398537062805197402130321085baa8956083985370628051213085baa895a39560839853805185ba95b6b576a8957685b365507398537062603185ba75ba73b895b6b57676856185)) = box27696_5_gram13_run0 := by decide +kernel

private def box27696_5_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_5_gram13_run0.bind (run row27696Orientation.signs 18 0x32a992767685618597402130321085ba32a9a3b89276a895768560839853706280519740))).map Grid.toRows)
private def box27696_5_gram13_run32 : Option (Grid 12) := box27696_5_gram13_run32Rows.map Grid.ofRows
private theorem box27696_5_gram13_run32_eq : (box27696_5_gram13_run0.bind (run row27696Orientation.signs 18 0x32a992767685618597402130321085ba32a9a3b89276a895768560839853706280519740)) = box27696_5_gram13_run32 := by decide +kernel

private theorem box27696_5_gram13_run : box27696_5_gram12_left.bind (run row27696Orientation.signs 50 0x32a992767685618597402130321085ba32a9a3b89276a8957685608398537062805197402130321085baa8956083985370628051213085baa895a39560839853805185ba95b6b576a8957685b365507398537062603185ba75ba73b895b6b57676856185) = box27696_5_gram13_run32 :=
  run_from_eq row27696Orientation.signs 32 18 0x32a992767685618597402130321085ba32a9a3b89276a8957685608398537062805197402130321085baa8956083985370628051213085baa895a39560839853805185ba95b6b576a8957685b365507398537062603185ba75ba73b895b6b57676856185 box27696_5_gram13_run0_eq (box27696_5_gram13_run32_eq)

private def box27696_5_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_5_gram13_run32 0 0 6 7 (134296335379156) false).map Grid.toRows)
private def box27696_5_gram13_left : Option (Grid 12) := box27696_5_gram13_leftRows.map Grid.ofRows
private theorem box27696_5_gram13_left_eq : splitChild? row27696Orientation.signs box27696_5_gram13_run32 0 0 6 7 (134296335379156) false = box27696_5_gram13_left := by decide +kernel

private def box27696_5_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_5_gram13_run32 0 0 6 7 (134296335379156) true).map Grid.toRows)
private def box27696_5_gram13_right : Option (Grid 12) := box27696_5_gram13_rightRows.map Grid.ofRows
private theorem box27696_5_gram13_right_eq : splitChild? row27696Orientation.signs box27696_5_gram13_run32 0 0 6 7 (134296335379156) true = box27696_5_gram13_right := by decide +kernel

private def box27696_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_5_gram13_left.bind (run row27696Orientation.signs 32 0x907497636372706273516031403176212130321032b96187b396b29692764395437592a3975363727362716254712130321032a9a3b861879276a895a395716297402130321075ba32a995b6b5769276706221303210))).map Grid.toRows)
private def box27696_5_gram14_run0 : Option (Grid 12) := box27696_5_gram14_run0Rows.map Grid.ofRows
private theorem box27696_5_gram14_run0_eq : (box27696_5_gram13_left.bind (run row27696Orientation.signs 32 0x907497636372706273516031403176212130321032b96187b396b29692764395437592a3975363727362716254712130321032a9a3b861879276a895a395716297402130321075ba32a995b6b5769276706221303210)) = box27696_5_gram14_run0 := by decide +kernel

private def box27696_5_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_5_gram14_run0.bind (run row27696Orientation.signs 11 0x907497636372706273516031403176212130321032b9))).map Grid.toRows)
private def box27696_5_gram14_run32 : Option (Grid 12) := box27696_5_gram14_run32Rows.map Grid.ofRows
private theorem box27696_5_gram14_run32_eq : (box27696_5_gram14_run0.bind (run row27696Orientation.signs 11 0x907497636372706273516031403176212130321032b9)) = box27696_5_gram14_run32 := by decide +kernel

private theorem box27696_5_gram14_run : box27696_5_gram13_left.bind (run row27696Orientation.signs 43 0x907497636372706273516031403176212130321032b96187b396b29692764395437592a3975363727362716254712130321032a9a3b861879276a895a395716297402130321075ba32a995b6b5769276706221303210) = box27696_5_gram14_run32 :=
  run_from_eq row27696Orientation.signs 32 11 0x907497636372706273516031403176212130321032b96187b396b29692764395437592a3975363727362716254712130321032a9a3b861879276a895a395716297402130321075ba32a995b6b5769276706221303210 box27696_5_gram14_run0_eq (box27696_5_gram14_run32_eq)

def box27696_5_gram14 : Tree 12 := .close 43 0x907497636372706273516031403176212130321032b96187b396b29692764395437592a3975363727362716254712130321032a9a3b861879276a895a395716297402130321075ba32a995b6b5769276706221303210
private theorem box27696_5_gram14_checked : box27696_5_gram14.checkToFrom row27696Orientation.signs (fun _ => false) box27696_5_gram13_left = true :=
  Tree.checkToFrom_close_eq box27696_5_gram14_run (by decide +kernel)

private def box27696_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_5_gram13_right.bind (run row27696Orientation.signs 1 0xb576))).map Grid.toRows)
private def box27696_5_gram15_run0 : Option (Grid 12) := box27696_5_gram15_run0Rows.map Grid.ofRows
private theorem box27696_5_gram15_run0_eq : (box27696_5_gram13_right.bind (run row27696Orientation.signs 1 0xb576)) = box27696_5_gram15_run0 := by decide +kernel

private theorem box27696_5_gram15_run : box27696_5_gram13_right.bind (run row27696Orientation.signs 1 0xb576) = box27696_5_gram15_run0 :=
  box27696_5_gram15_run0_eq

def box27696_5_gram15 : Tree 12 := .close 1 0xb576
private theorem box27696_5_gram15_checked : box27696_5_gram15.checkToFrom row27696Orientation.signs (fun _ => false) box27696_5_gram13_right = true :=
  Tree.checkToFrom_close_eq box27696_5_gram15_run (by decide +kernel)

def box27696_5_gram13 : Tree 12 := .split 50 0x32a992767685618597402130321085ba32a9a3b89276a8957685608398537062805197402130321085baa8956083985370628051213085baa895a39560839853805185ba95b6b576a8957685b365507398537062603185ba75ba73b895b6b57676856185 6 7 (134296335379156) box27696_5_gram14 box27696_5_gram15
private theorem box27696_5_gram13_checked : box27696_5_gram13.checkToFrom row27696Orientation.signs (fun _ => false) box27696_5_gram12_left = true :=
  Tree.checkToFrom_split_eq box27696_5_gram13_run box27696_5_gram13_left_eq box27696_5_gram13_right_eq box27696_5_gram14_checked box27696_5_gram15_checked

private def box27696_5_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_5_gram12_right.bind (run row27696Orientation.signs 32 0xb270b24070bab7a8a8b742b7b0a7b087a095b074a0745073b072a0727062a0518051603185bab7a8a8b7a4b7a186b5767385618550737062603185baa4b873b8b7a8a8b76185b365b593))).map Grid.toRows)
private def box27696_5_gram16_run0 : Option (Grid 12) := box27696_5_gram16_run0Rows.map Grid.ofRows
private theorem box27696_5_gram16_run0_eq : (box27696_5_gram12_right.bind (run row27696Orientation.signs 32 0xb270b24070bab7a8a8b742b7b0a7b087a095b074a0745073b072a0727062a0518051603185bab7a8a8b7a4b7a186b5767385618550737062603185baa4b873b8b7a8a8b76185b365b593)) = box27696_5_gram16_run0 := by decide +kernel

private def box27696_5_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_5_gram16_run0.bind (run row27696Orientation.signs 5 0xb270b24070bab7a8a8b7))).map Grid.toRows)
private def box27696_5_gram16_run32 : Option (Grid 12) := box27696_5_gram16_run32Rows.map Grid.ofRows
private theorem box27696_5_gram16_run32_eq : (box27696_5_gram16_run0.bind (run row27696Orientation.signs 5 0xb270b24070bab7a8a8b7)) = box27696_5_gram16_run32 := by decide +kernel

private theorem box27696_5_gram16_run : box27696_5_gram12_right.bind (run row27696Orientation.signs 37 0xb270b24070bab7a8a8b742b7b0a7b087a095b074a0745073b072a0727062a0518051603185bab7a8a8b7a4b7a186b5767385618550737062603185baa4b873b8b7a8a8b76185b365b593) = box27696_5_gram16_run32 :=
  run_from_eq row27696Orientation.signs 32 5 0xb270b24070bab7a8a8b742b7b0a7b087a095b074a0745073b072a0727062a0518051603185bab7a8a8b7a4b7a186b5767385618550737062603185baa4b873b8b7a8a8b76185b365b593 box27696_5_gram16_run0_eq (box27696_5_gram16_run32_eq)

def box27696_5_gram16 : Tree 12 := .close 37 0xb270b24070bab7a8a8b742b7b0a7b087a095b074a0745073b072a0727062a0518051603185bab7a8a8b7a4b7a186b5767385618550737062603185baa4b873b8b7a8a8b76185b365b593
private theorem box27696_5_gram16_checked : box27696_5_gram16.checkToFrom row27696Orientation.signs (fun _ => false) box27696_5_gram12_right = true :=
  Tree.checkToFrom_close_eq box27696_5_gram16_run (by decide +kernel)

def box27696_5_gram12 : Tree 12 := .split 23 0x85ba97a3a863a653a3b8a895a395b365a365b5939853a65385baa3b8b365b593b365b593b3657186b5767563a672 7 11 (-66641564686245) box27696_5_gram13 box27696_5_gram16
private theorem box27696_5_gram12_checked : box27696_5_gram12.checkToFrom row27696Orientation.signs (fun _ => false) box27696_5_gram2_right = true :=
  Tree.checkToFrom_split_eq box27696_5_gram12_run box27696_5_gram12_left_eq box27696_5_gram12_right_eq box27696_5_gram13_checked box27696_5_gram16_checked

def box27696_5_gram2 : Tree 12 := .split 1 0xa8b7 6 7 (99960511574775) box27696_5_gram3 box27696_5_gram12
private theorem box27696_5_gram2_checked : box27696_5_gram2.checkToFrom row27696Orientation.signs (fun _ => false) box27696_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box27696_5_gram2_run box27696_5_gram2_left_eq box27696_5_gram2_right_eq box27696_5_gram3_checked box27696_5_gram12_checked

def box27696_5_gram0 : Tree 12 := .split 9 0xb586b386a695739561839863856376818531 7 11 (-113219021286511) box27696_5_gram1 box27696_5_gram2
private theorem box27696_5_gram0_checked : box27696_5_gram0.checkToFrom row27696Orientation.signs (fun _ => false) box27696_5_start = true :=
  Tree.checkToFrom_split_eq box27696_5_gram0_run box27696_5_gram0_left_eq box27696_5_gram0_right_eq box27696_5_gram1_checked box27696_5_gram2_checked

def box27696_5 : CoherenceTree 12 := .box box27696_5_gram0

theorem box27696_5_checked : box27696_5.withAngles row27696Pattern row27696Orientation.signs row27696Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27696Pattern) (s := row27696Orientation.signs) (cuts := row27696Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box27696_5_gram0)
    box27696_5_start_eq box27696_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
