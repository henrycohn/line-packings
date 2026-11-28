module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30612Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30612Box08.Bounds

/-! # Gram checks for row 30612 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30612_8_gram74_run : box30612_8_gram22_right.bind (run row30612Orientation.signs 0 0x0) = box30612_8_gram22_right :=
  run_from_zero row30612Orientation.signs 0 box30612_8_gram22_right

private def box30612_8_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_8_gram22_right 0 0 8 10 (-72610256770087) false).map Grid.toRows)
private def box30612_8_gram74_left : Option (Grid 12) := box30612_8_gram74_leftRows.map Grid.ofRows
private theorem box30612_8_gram74_left_eq : splitChild? row30612Orientation.signs box30612_8_gram22_right 0 0 8 10 (-72610256770087) false = box30612_8_gram74_left := by decide +kernel

private def box30612_8_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_8_gram22_right 0 0 8 10 (-72610256770087) true).map Grid.toRows)
private def box30612_8_gram74_right : Option (Grid 12) := box30612_8_gram74_rightRows.map Grid.ofRows
private theorem box30612_8_gram74_right_eq : splitChild? row30612Orientation.signs box30612_8_gram22_right 0 0 8 10 (-72610256770087) true = box30612_8_gram74_right := by decide +kernel

private theorem box30612_8_gram75_run : box30612_8_gram74_left.bind (run row30612Orientation.signs 0 0x0) = box30612_8_gram74_left :=
  run_from_zero row30612Orientation.signs 0 box30612_8_gram74_left

private def box30612_8_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_8_gram74_left 0 0 8 9 (150373610794341) false).map Grid.toRows)
private def box30612_8_gram75_left : Option (Grid 12) := box30612_8_gram75_leftRows.map Grid.ofRows
private theorem box30612_8_gram75_left_eq : splitChild? row30612Orientation.signs box30612_8_gram74_left 0 0 8 9 (150373610794341) false = box30612_8_gram75_left := by decide +kernel

private def box30612_8_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_8_gram74_left 0 0 8 9 (150373610794341) true).map Grid.toRows)
private def box30612_8_gram75_right : Option (Grid 12) := box30612_8_gram75_rightRows.map Grid.ofRows
private theorem box30612_8_gram75_right_eq : splitChild? row30612Orientation.signs box30612_8_gram74_left 0 0 8 9 (150373610794341) true = box30612_8_gram75_right := by decide +kernel

private theorem box30612_8_gram76_run : box30612_8_gram75_left.bind (run row30612Orientation.signs 0 0x0) = box30612_8_gram75_left :=
  run_from_zero row30612Orientation.signs 0 box30612_8_gram75_left

private def box30612_8_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_8_gram75_left 0 0 8 10 (-93977199178330) false).map Grid.toRows)
private def box30612_8_gram76_left : Option (Grid 12) := box30612_8_gram76_leftRows.map Grid.ofRows
private theorem box30612_8_gram76_left_eq : splitChild? row30612Orientation.signs box30612_8_gram75_left 0 0 8 10 (-93977199178330) false = box30612_8_gram76_left := by decide +kernel

private def box30612_8_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_8_gram75_left 0 0 8 10 (-93977199178330) true).map Grid.toRows)
private def box30612_8_gram76_right : Option (Grid 12) := box30612_8_gram76_rightRows.map Grid.ofRows
private theorem box30612_8_gram76_right_eq : splitChild? row30612Orientation.signs box30612_8_gram75_left 0 0 8 10 (-93977199178330) true = box30612_8_gram76_right := by decide +kernel

private def box30612_8_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_8_gram76_left.bind (run row30612Orientation.signs 1 0xa098))).map Grid.toRows)
private def box30612_8_gram77_run0 : Option (Grid 12) := box30612_8_gram77_run0Rows.map Grid.ofRows
private theorem box30612_8_gram77_run0_eq : (box30612_8_gram76_left.bind (run row30612Orientation.signs 1 0xa098)) = box30612_8_gram77_run0 := by decide +kernel

private theorem box30612_8_gram77_run : box30612_8_gram76_left.bind (run row30612Orientation.signs 1 0xa098) = box30612_8_gram77_run0 :=
  box30612_8_gram77_run0_eq

def box30612_8_gram77 : Tree 12 := .close 1 0xa098
private theorem box30612_8_gram77_checked : box30612_8_gram77.checkToFrom row30612Orientation.signs (fun _ => false) box30612_8_gram76_left = true :=
  Tree.checkToFrom_close_eq box30612_8_gram77_run (by decide +kernel)

private def box30612_8_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_8_gram76_right.bind (run row30612Orientation.signs 1 0x85a7))).map Grid.toRows)
private def box30612_8_gram78_run0 : Option (Grid 12) := box30612_8_gram78_run0Rows.map Grid.ofRows
private theorem box30612_8_gram78_run0_eq : (box30612_8_gram76_right.bind (run row30612Orientation.signs 1 0x85a7)) = box30612_8_gram78_run0 := by decide +kernel

private theorem box30612_8_gram78_run : box30612_8_gram76_right.bind (run row30612Orientation.signs 1 0x85a7) = box30612_8_gram78_run0 :=
  box30612_8_gram78_run0_eq

private def box30612_8_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_8_gram78_run0 0 0 8 9 (132170548749498) false).map Grid.toRows)
private def box30612_8_gram78_left : Option (Grid 12) := box30612_8_gram78_leftRows.map Grid.ofRows
private theorem box30612_8_gram78_left_eq : splitChild? row30612Orientation.signs box30612_8_gram78_run0 0 0 8 9 (132170548749498) false = box30612_8_gram78_left := by decide +kernel

private def box30612_8_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_8_gram78_run0 0 0 8 9 (132170548749498) true).map Grid.toRows)
private def box30612_8_gram78_right : Option (Grid 12) := box30612_8_gram78_rightRows.map Grid.ofRows
private theorem box30612_8_gram78_right_eq : splitChild? row30612Orientation.signs box30612_8_gram78_run0 0 0 8 9 (132170548749498) true = box30612_8_gram78_right := by decide +kernel

private def box30612_8_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_8_gram78_left.bind (run row30612Orientation.signs 7 0x63b980939064b64394a8b498b398))).map Grid.toRows)
private def box30612_8_gram79_run0 : Option (Grid 12) := box30612_8_gram79_run0Rows.map Grid.ofRows
private theorem box30612_8_gram79_run0_eq : (box30612_8_gram78_left.bind (run row30612Orientation.signs 7 0x63b980939064b64394a8b498b398)) = box30612_8_gram79_run0 := by decide +kernel

private theorem box30612_8_gram79_run : box30612_8_gram78_left.bind (run row30612Orientation.signs 7 0x63b980939064b64394a8b498b398) = box30612_8_gram79_run0 :=
  box30612_8_gram79_run0_eq

private def box30612_8_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_8_gram79_run0 0 0 8 10 (-83293727974209) false).map Grid.toRows)
private def box30612_8_gram79_left : Option (Grid 12) := box30612_8_gram79_leftRows.map Grid.ofRows
private theorem box30612_8_gram79_left_eq : splitChild? row30612Orientation.signs box30612_8_gram79_run0 0 0 8 10 (-83293727974209) false = box30612_8_gram79_left := by decide +kernel

private def box30612_8_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_8_gram79_run0 0 0 8 10 (-83293727974209) true).map Grid.toRows)
private def box30612_8_gram79_right : Option (Grid 12) := box30612_8_gram79_rightRows.map Grid.ofRows
private theorem box30612_8_gram79_right_eq : splitChild? row30612Orientation.signs box30612_8_gram79_run0 0 0 8 10 (-83293727974209) true = box30612_8_gram79_right := by decide +kernel

private def box30612_8_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_8_gram79_left.bind (run row30612Orientation.signs 32 0x62545462645242515431213043b831b8b4a8b1a82197b17581a471a4a184a16391638163b492316063b932b953b854a74297b6a385ba86a9b7a894a874a8a39885a7))).map Grid.toRows)
private def box30612_8_gram80_run0 : Option (Grid 12) := box30612_8_gram80_run0Rows.map Grid.ofRows
private theorem box30612_8_gram80_run0_eq : (box30612_8_gram79_left.bind (run row30612Orientation.signs 32 0x62545462645242515431213043b831b8b4a8b1a82197b17581a471a4a184a16391638163b492316063b932b953b854a74297b6a385ba86a9b7a894a874a8a39885a7)) = box30612_8_gram80_run0 := by decide +kernel

private def box30612_8_gram80_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_8_gram80_run0.bind (run row30612Orientation.signs 1 0x6254))).map Grid.toRows)
private def box30612_8_gram80_run32 : Option (Grid 12) := box30612_8_gram80_run32Rows.map Grid.ofRows
private theorem box30612_8_gram80_run32_eq : (box30612_8_gram80_run0.bind (run row30612Orientation.signs 1 0x6254)) = box30612_8_gram80_run32 := by decide +kernel

private theorem box30612_8_gram80_run : box30612_8_gram79_left.bind (run row30612Orientation.signs 33 0x62545462645242515431213043b831b8b4a8b1a82197b17581a471a4a184a16391638163b492316063b932b953b854a74297b6a385ba86a9b7a894a874a8a39885a7) = box30612_8_gram80_run32 :=
  run_from_eq row30612Orientation.signs 32 1 0x62545462645242515431213043b831b8b4a8b1a82197b17581a471a4a184a16391638163b492316063b932b953b854a74297b6a385ba86a9b7a894a874a8a39885a7 box30612_8_gram80_run0_eq (box30612_8_gram80_run32_eq)

def box30612_8_gram80 : Tree 12 := .close 33 0x62545462645242515431213043b831b8b4a8b1a82197b17581a471a4a184a16391638163b492316063b932b953b854a74297b6a385ba86a9b7a894a874a8a39885a7
private theorem box30612_8_gram80_checked : box30612_8_gram80.checkToFrom row30612Orientation.signs (fun _ => false) box30612_8_gram79_left = true :=
  Tree.checkToFrom_close_eq box30612_8_gram80_run (by decide +kernel)

private def box30612_8_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_8_gram79_right.bind (run row30612Orientation.signs 20 0x50869175809395b886a7b4a754a742977694718481649064816085ba86b9b7a894a874a886a4b643))).map Grid.toRows)
private def box30612_8_gram81_run0 : Option (Grid 12) := box30612_8_gram81_run0Rows.map Grid.ofRows
private theorem box30612_8_gram81_run0_eq : (box30612_8_gram79_right.bind (run row30612Orientation.signs 20 0x50869175809395b886a7b4a754a742977694718481649064816085ba86b9b7a894a874a886a4b643)) = box30612_8_gram81_run0 := by decide +kernel

private theorem box30612_8_gram81_run : box30612_8_gram79_right.bind (run row30612Orientation.signs 20 0x50869175809395b886a7b4a754a742977694718481649064816085ba86b9b7a894a874a886a4b643) = box30612_8_gram81_run0 :=
  box30612_8_gram81_run0_eq

private def box30612_8_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_8_gram81_run0 0 0 8 9 (123069017727077) false).map Grid.toRows)
private def box30612_8_gram81_left : Option (Grid 12) := box30612_8_gram81_leftRows.map Grid.ofRows
private theorem box30612_8_gram81_left_eq : splitChild? row30612Orientation.signs box30612_8_gram81_run0 0 0 8 9 (123069017727077) false = box30612_8_gram81_left := by decide +kernel

private def box30612_8_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_8_gram81_run0 0 0 8 9 (123069017727077) true).map Grid.toRows)
private def box30612_8_gram81_right : Option (Grid 12) := box30612_8_gram81_rightRows.map Grid.ofRows
private theorem box30612_8_gram81_right_eq : splitChild? row30612Orientation.signs box30612_8_gram81_run0 0 0 8 9 (123069017727077) true = box30612_8_gram81_right := by decide +kernel

private def box30612_8_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_8_gram81_left.bind (run row30612Orientation.signs 32 0x31a6a184819391636153614353714361316053b831b885a7b17581a471a47584a1849164b1a3a5635463a16381636153605253715041543153b886a785a754a771a47584a1848193a163916350634063537176315431316063b973a871a4a1849164a163b6438160316086b9a3b963b953b843b894a8b498b398a398))).map Grid.toRows)
private def box30612_8_gram82_run0 : Option (Grid 12) := box30612_8_gram82_run0Rows.map Grid.ofRows
private theorem box30612_8_gram82_run0_eq : (box30612_8_gram81_left.bind (run row30612Orientation.signs 32 0x31a6a184819391636153614353714361316053b831b885a7b17581a471a47584a1849164b1a3a5635463a16381636153605253715041543153b886a785a754a771a47584a1848193a163916350634063537176315431316063b973a871a4a1849164a163b6438160316086b9a3b963b953b843b894a8b498b398a398)) = box30612_8_gram82_run0 := by decide +kernel

private def box30612_8_gram82_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_8_gram82_run0.bind (run row30612Orientation.signs 30 0x31a6a184819391636153614353714361316053b831b885a7b17581a471a47584a1849164b1a3a5635463a16381636153605253715041543153b886a7))).map Grid.toRows)
private def box30612_8_gram82_run32 : Option (Grid 12) := box30612_8_gram82_run32Rows.map Grid.ofRows
private theorem box30612_8_gram82_run32_eq : (box30612_8_gram82_run0.bind (run row30612Orientation.signs 30 0x31a6a184819391636153614353714361316053b831b885a7b17581a471a47584a1849164b1a3a5635463a16381636153605253715041543153b886a7)) = box30612_8_gram82_run32 := by decide +kernel

private theorem box30612_8_gram82_run : box30612_8_gram81_left.bind (run row30612Orientation.signs 62 0x31a6a184819391636153614353714361316053b831b885a7b17581a471a47584a1849164b1a3a5635463a16381636153605253715041543153b886a785a754a771a47584a1848193a163916350634063537176315431316063b973a871a4a1849164a163b6438160316086b9a3b963b953b843b894a8b498b398a398) = box30612_8_gram82_run32 :=
  run_from_eq row30612Orientation.signs 32 30 0x31a6a184819391636153614353714361316053b831b885a7b17581a471a47584a1849164b1a3a5635463a16381636153605253715041543153b886a785a754a771a47584a1848193a163916350634063537176315431316063b973a871a4a1849164a163b6438160316086b9a3b963b953b843b894a8b498b398a398 box30612_8_gram82_run0_eq (box30612_8_gram82_run32_eq)

def box30612_8_gram82 : Tree 12 := .close 62 0x31a6a184819391636153614353714361316053b831b885a7b17581a471a47584a1849164b1a3a5635463a16381636153605253715041543153b886a785a754a771a47584a1848193a163916350634063537176315431316063b973a871a4a1849164a163b6438160316086b9a3b963b953b843b894a8b498b398a398
private theorem box30612_8_gram82_checked : box30612_8_gram82.checkToFrom row30612Orientation.signs (fun _ => false) box30612_8_gram81_left = true :=
  Tree.checkToFrom_close_eq box30612_8_gram82_run (by decide +kernel)

private def box30612_8_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_8_gram81_right.bind (run row30612Orientation.signs 24 0x654353425431316032404230532063b932b953b843b8b4a8b698429750869264b643b49285ba86b986a994a8ba98b398))).map Grid.toRows)
private def box30612_8_gram83_run0 : Option (Grid 12) := box30612_8_gram83_run0Rows.map Grid.ofRows
private theorem box30612_8_gram83_run0_eq : (box30612_8_gram81_right.bind (run row30612Orientation.signs 24 0x654353425431316032404230532063b932b953b843b8b4a8b698429750869264b643b49285ba86b986a994a8ba98b398)) = box30612_8_gram83_run0 := by decide +kernel

private theorem box30612_8_gram83_run : box30612_8_gram81_right.bind (run row30612Orientation.signs 24 0x654353425431316032404230532063b932b953b843b8b4a8b698429750869264b643b49285ba86b986a994a8ba98b398) = box30612_8_gram83_run0 :=
  box30612_8_gram83_run0_eq

def box30612_8_gram83 : Tree 12 := .close 24 0x654353425431316032404230532063b932b953b843b8b4a8b698429750869264b643b49285ba86b986a994a8ba98b398
private theorem box30612_8_gram83_checked : box30612_8_gram83.checkToFrom row30612Orientation.signs (fun _ => false) box30612_8_gram81_right = true :=
  Tree.checkToFrom_close_eq box30612_8_gram83_run (by decide +kernel)

def box30612_8_gram81 : Tree 12 := .split 20 0x50869175809395b886a7b4a754a742977694718481649064816085ba86b9b7a894a874a886a4b643 8 9 (123069017727077) box30612_8_gram82 box30612_8_gram83
private theorem box30612_8_gram81_checked : box30612_8_gram81.checkToFrom row30612Orientation.signs (fun _ => false) box30612_8_gram79_right = true :=
  Tree.checkToFrom_split_eq box30612_8_gram81_run box30612_8_gram81_left_eq box30612_8_gram81_right_eq box30612_8_gram82_checked box30612_8_gram83_checked

def box30612_8_gram79 : Tree 12 := .split 7 0x63b980939064b64394a8b498b398 8 10 (-83293727974209) box30612_8_gram80 box30612_8_gram81
private theorem box30612_8_gram79_checked : box30612_8_gram79.checkToFrom row30612Orientation.signs (fun _ => false) box30612_8_gram78_left = true :=
  Tree.checkToFrom_split_eq box30612_8_gram79_run box30612_8_gram79_left_eq box30612_8_gram79_right_eq box30612_8_gram80_checked box30612_8_gram81_checked

private def box30612_8_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_8_gram78_right.bind (run row30612Orientation.signs 1 0xa098))).map Grid.toRows)
private def box30612_8_gram84_run0 : Option (Grid 12) := box30612_8_gram84_run0Rows.map Grid.ofRows
private theorem box30612_8_gram84_run0_eq : (box30612_8_gram78_right.bind (run row30612Orientation.signs 1 0xa098)) = box30612_8_gram84_run0 := by decide +kernel

private theorem box30612_8_gram84_run : box30612_8_gram78_right.bind (run row30612Orientation.signs 1 0xa098) = box30612_8_gram84_run0 :=
  box30612_8_gram84_run0_eq

def box30612_8_gram84 : Tree 12 := .close 1 0xa098
private theorem box30612_8_gram84_checked : box30612_8_gram84.checkToFrom row30612Orientation.signs (fun _ => false) box30612_8_gram78_right = true :=
  Tree.checkToFrom_close_eq box30612_8_gram84_run (by decide +kernel)

def box30612_8_gram78 : Tree 12 := .split 1 0x85a7 8 9 (132170548749498) box30612_8_gram79 box30612_8_gram84
private theorem box30612_8_gram78_checked : box30612_8_gram78.checkToFrom row30612Orientation.signs (fun _ => false) box30612_8_gram76_right = true :=
  Tree.checkToFrom_split_eq box30612_8_gram78_run box30612_8_gram78_left_eq box30612_8_gram78_right_eq box30612_8_gram79_checked box30612_8_gram84_checked

def box30612_8_gram76 : Tree 12 := .split 0 0x0 8 10 (-93977199178330) box30612_8_gram77 box30612_8_gram78
private theorem box30612_8_gram76_checked : box30612_8_gram76.checkToFrom row30612Orientation.signs (fun _ => false) box30612_8_gram75_left = true :=
  Tree.checkToFrom_split_eq box30612_8_gram76_run box30612_8_gram76_left_eq box30612_8_gram76_right_eq box30612_8_gram77_checked box30612_8_gram78_checked

private def box30612_8_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_8_gram75_right.bind (run row30612Orientation.signs 3 0xa89797849483))).map Grid.toRows)
private def box30612_8_gram85_run0 : Option (Grid 12) := box30612_8_gram85_run0Rows.map Grid.ofRows
private theorem box30612_8_gram85_run0_eq : (box30612_8_gram75_right.bind (run row30612Orientation.signs 3 0xa89797849483)) = box30612_8_gram85_run0 := by decide +kernel

private theorem box30612_8_gram85_run : box30612_8_gram75_right.bind (run row30612Orientation.signs 3 0xa89797849483) = box30612_8_gram85_run0 :=
  box30612_8_gram85_run0_eq

def box30612_8_gram85 : Tree 12 := .close 3 0xa89797849483
private theorem box30612_8_gram85_checked : box30612_8_gram85.checkToFrom row30612Orientation.signs (fun _ => false) box30612_8_gram75_right = true :=
  Tree.checkToFrom_close_eq box30612_8_gram85_run (by decide +kernel)

def box30612_8_gram75 : Tree 12 := .split 0 0x0 8 9 (150373610794341) box30612_8_gram76 box30612_8_gram85
private theorem box30612_8_gram75_checked : box30612_8_gram75.checkToFrom row30612Orientation.signs (fun _ => false) box30612_8_gram74_left = true :=
  Tree.checkToFrom_split_eq box30612_8_gram75_run box30612_8_gram75_left_eq box30612_8_gram75_right_eq box30612_8_gram76_checked box30612_8_gram85_checked

private def box30612_8_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_8_gram74_right.bind (run row30612Orientation.signs 2 0xa78474a8))).map Grid.toRows)
private def box30612_8_gram86_run0 : Option (Grid 12) := box30612_8_gram86_run0Rows.map Grid.ofRows
private theorem box30612_8_gram86_run0_eq : (box30612_8_gram74_right.bind (run row30612Orientation.signs 2 0xa78474a8)) = box30612_8_gram86_run0 := by decide +kernel

private theorem box30612_8_gram86_run : box30612_8_gram74_right.bind (run row30612Orientation.signs 2 0xa78474a8) = box30612_8_gram86_run0 :=
  box30612_8_gram86_run0_eq

def box30612_8_gram86 : Tree 12 := .close 2 0xa78474a8
private theorem box30612_8_gram86_checked : box30612_8_gram86.checkToFrom row30612Orientation.signs (fun _ => false) box30612_8_gram74_right = true :=
  Tree.checkToFrom_close_eq box30612_8_gram86_run (by decide +kernel)

def box30612_8_gram74 : Tree 12 := .split 0 0x0 8 10 (-72610256770087) box30612_8_gram75 box30612_8_gram86
theorem box30612_8_gram74_checked : box30612_8_gram74.checkToFrom row30612Orientation.signs (fun _ => false) box30612_8_gram22_right = true :=
  Tree.checkToFrom_split_eq box30612_8_gram74_run box30612_8_gram74_left_eq box30612_8_gram74_right_eq box30612_8_gram75_checked box30612_8_gram86_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
