module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box14.Bounds

/-! # Gram checks for row 21995 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21995_14_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram226_left.bind (run row21995Orientation.signs 8 0x21307053321073857032325021505310))).map Grid.toRows)
private def box21995_14_gram227_run0 : Option (Grid 12) := box21995_14_gram227_run0Rows.map Grid.ofRows
private theorem box21995_14_gram227_run0_eq : (box21995_14_gram226_left.bind (run row21995Orientation.signs 8 0x21307053321073857032325021505310)) = box21995_14_gram227_run0 := by decide +kernel

private theorem box21995_14_gram227_run : box21995_14_gram226_left.bind (run row21995Orientation.signs 8 0x21307053321073857032325021505310) = box21995_14_gram227_run0 :=
  box21995_14_gram227_run0_eq

private def box21995_14_gram227_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram227_run0 0 0 1 11 (109873839227541) false).map Grid.toRows)
private def box21995_14_gram227_left : Option (Grid 12) := box21995_14_gram227_leftRows.map Grid.ofRows
private theorem box21995_14_gram227_left_eq : splitChild? row21995Orientation.signs box21995_14_gram227_run0 0 0 1 11 (109873839227541) false = box21995_14_gram227_left := by decide +kernel

private def box21995_14_gram227_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram227_run0 0 0 1 11 (109873839227541) true).map Grid.toRows)
private def box21995_14_gram227_right : Option (Grid 12) := box21995_14_gram227_rightRows.map Grid.ofRows
private theorem box21995_14_gram227_right_eq : splitChild? row21995Orientation.signs box21995_14_gram227_run0 0 0 1 11 (109873839227541) true = box21995_14_gram227_right := by decide +kernel

private theorem box21995_14_gram228_run : box21995_14_gram227_left.bind (run row21995Orientation.signs 0 0x0) = box21995_14_gram227_left :=
  run_from_zero row21995Orientation.signs 0 box21995_14_gram227_left

private def box21995_14_gram228_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram227_left 0 0 0 5 (171733176178350) false).map Grid.toRows)
private def box21995_14_gram228_left : Option (Grid 12) := box21995_14_gram228_leftRows.map Grid.ofRows
private theorem box21995_14_gram228_left_eq : splitChild? row21995Orientation.signs box21995_14_gram227_left 0 0 0 5 (171733176178350) false = box21995_14_gram228_left := by decide +kernel

private def box21995_14_gram228_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram227_left 0 0 0 5 (171733176178350) true).map Grid.toRows)
private def box21995_14_gram228_right : Option (Grid 12) := box21995_14_gram228_rightRows.map Grid.ofRows
private theorem box21995_14_gram228_right_eq : splitChild? row21995Orientation.signs box21995_14_gram227_left 0 0 0 5 (171733176178350) true = box21995_14_gram228_right := by decide +kernel

private def box21995_14_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram228_left.bind (run row21995Orientation.signs 10 0x3251213053203251213053203210213032102150))).map Grid.toRows)
private def box21995_14_gram229_run0 : Option (Grid 12) := box21995_14_gram229_run0Rows.map Grid.ofRows
private theorem box21995_14_gram229_run0_eq : (box21995_14_gram228_left.bind (run row21995Orientation.signs 10 0x3251213053203251213053203210213032102150)) = box21995_14_gram229_run0 := by decide +kernel

private theorem box21995_14_gram229_run : box21995_14_gram228_left.bind (run row21995Orientation.signs 10 0x3251213053203251213053203210213032102150) = box21995_14_gram229_run0 :=
  box21995_14_gram229_run0_eq

def box21995_14_gram229 : Tree 12 := .close 10 0x3251213053203251213053203210213032102150
private theorem box21995_14_gram229_checked : box21995_14_gram229.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram228_left = true :=
  Tree.checkToFrom_close_eq box21995_14_gram229_run (by decide +kernel)

private def box21995_14_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram228_right.bind (run row21995Orientation.signs 16 0x7052753271322130712032107385753221303210213032107385805321505310))).map Grid.toRows)
private def box21995_14_gram230_run0 : Option (Grid 12) := box21995_14_gram230_run0Rows.map Grid.ofRows
private theorem box21995_14_gram230_run0_eq : (box21995_14_gram228_right.bind (run row21995Orientation.signs 16 0x7052753271322130712032107385753221303210213032107385805321505310)) = box21995_14_gram230_run0 := by decide +kernel

private theorem box21995_14_gram230_run : box21995_14_gram228_right.bind (run row21995Orientation.signs 16 0x7052753271322130712032107385753221303210213032107385805321505310) = box21995_14_gram230_run0 :=
  box21995_14_gram230_run0_eq

private def box21995_14_gram230_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram230_run0 0 0 1 11 (107170656661913) false).map Grid.toRows)
private def box21995_14_gram230_left : Option (Grid 12) := box21995_14_gram230_leftRows.map Grid.ofRows
private theorem box21995_14_gram230_left_eq : splitChild? row21995Orientation.signs box21995_14_gram230_run0 0 0 1 11 (107170656661913) false = box21995_14_gram230_left := by decide +kernel

private def box21995_14_gram230_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram230_run0 0 0 1 11 (107170656661913) true).map Grid.toRows)
private def box21995_14_gram230_right : Option (Grid 12) := box21995_14_gram230_rightRows.map Grid.ofRows
private theorem box21995_14_gram230_right_eq : splitChild? row21995Orientation.signs box21995_14_gram230_run0 0 0 1 11 (107170656661913) true = box21995_14_gram230_right := by decide +kernel

private def box21995_14_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram230_left.bind (run row21995Orientation.signs 32 0x73b8b73273b8b73273b8b732738575327385a16461b27532a6b0b6907385753260b2b690738560b2753285b1a1b0b69073b8a0879083a8b260b2b7328132b690a187738598b385b382b380b3a8b260b2b690b31082b38253a0b2b351b251b051))).map Grid.toRows)
private def box21995_14_gram231_run0 : Option (Grid 12) := box21995_14_gram231_run0Rows.map Grid.ofRows
private theorem box21995_14_gram231_run0_eq : (box21995_14_gram230_left.bind (run row21995Orientation.signs 32 0x73b8b73273b8b73273b8b732738575327385a16461b27532a6b0b6907385753260b2b690738560b2753285b1a1b0b69073b8a0879083a8b260b2b7328132b690a187738598b385b382b380b3a8b260b2b690b31082b38253a0b2b351b251b051)) = box21995_14_gram231_run0 := by decide +kernel

private def box21995_14_gram231_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram231_run0.bind (run row21995Orientation.signs 16 0x73b8b73273b8b73273b8b732738575327385a16461b27532a6b0b69073857532))).map Grid.toRows)
private def box21995_14_gram231_run32 : Option (Grid 12) := box21995_14_gram231_run32Rows.map Grid.ofRows
private theorem box21995_14_gram231_run32_eq : (box21995_14_gram231_run0.bind (run row21995Orientation.signs 16 0x73b8b73273b8b73273b8b732738575327385a16461b27532a6b0b69073857532)) = box21995_14_gram231_run32 := by decide +kernel

private theorem box21995_14_gram231_run : box21995_14_gram230_left.bind (run row21995Orientation.signs 48 0x73b8b73273b8b73273b8b732738575327385a16461b27532a6b0b6907385753260b2b690738560b2753285b1a1b0b69073b8a0879083a8b260b2b7328132b690a187738598b385b382b380b3a8b260b2b690b31082b38253a0b2b351b251b051) = box21995_14_gram231_run32 :=
  run_from_eq row21995Orientation.signs 32 16 0x73b8b73273b8b73273b8b732738575327385a16461b27532a6b0b6907385753260b2b690738560b2753285b1a1b0b69073b8a0879083a8b260b2b7328132b690a187738598b385b382b380b3a8b260b2b690b31082b38253a0b2b351b251b051 box21995_14_gram231_run0_eq (box21995_14_gram231_run32_eq)

private def box21995_14_gram231_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram231_run32 0 0 0 5 (174418622290075) false).map Grid.toRows)
private def box21995_14_gram231_left : Option (Grid 12) := box21995_14_gram231_leftRows.map Grid.ofRows
private theorem box21995_14_gram231_left_eq : splitChild? row21995Orientation.signs box21995_14_gram231_run32 0 0 0 5 (174418622290075) false = box21995_14_gram231_left := by decide +kernel

private def box21995_14_gram231_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram231_run32 0 0 0 5 (174418622290075) true).map Grid.toRows)
private def box21995_14_gram231_right : Option (Grid 12) := box21995_14_gram231_rightRows.map Grid.ofRows
private theorem box21995_14_gram231_right_eq : splitChild? row21995Orientation.signs box21995_14_gram231_run32 0 0 0 5 (174418622290075) true = box21995_14_gram231_right := by decide +kernel

private def box21995_14_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram231_left.bind (run row21995Orientation.signs 32 0x81b5b18585b3b382853281328271b251b32121307120321071baa16482b361b2b7328132b251b321a6b0b69021303210a087738585b382b380b382538053a8b2a0b260b27052753282b1b351b251b051b32121505310))).map Grid.toRows)
private def box21995_14_gram232_run0 : Option (Grid 12) := box21995_14_gram232_run0Rows.map Grid.ofRows
private theorem box21995_14_gram232_run0_eq : (box21995_14_gram231_left.bind (run row21995Orientation.signs 32 0x81b5b18585b3b382853281328271b251b32121307120321071baa16482b361b2b7328132b251b321a6b0b69021303210a087738585b382b380b382538053a8b2a0b260b27052753282b1b351b251b051b32121505310)) = box21995_14_gram232_run0 := by decide +kernel

private def box21995_14_gram232_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram232_run0.bind (run row21995Orientation.signs 11 0x81b5b18585b3b382853281328271b251b32121307120))).map Grid.toRows)
private def box21995_14_gram232_run32 : Option (Grid 12) := box21995_14_gram232_run32Rows.map Grid.ofRows
private theorem box21995_14_gram232_run32_eq : (box21995_14_gram232_run0.bind (run row21995Orientation.signs 11 0x81b5b18585b3b382853281328271b251b32121307120)) = box21995_14_gram232_run32 := by decide +kernel

private theorem box21995_14_gram232_run : box21995_14_gram231_left.bind (run row21995Orientation.signs 43 0x81b5b18585b3b382853281328271b251b32121307120321071baa16482b361b2b7328132b251b321a6b0b69021303210a087738585b382b380b382538053a8b2a0b260b27052753282b1b351b251b051b32121505310) = box21995_14_gram232_run32 :=
  run_from_eq row21995Orientation.signs 32 11 0x81b5b18585b3b382853281328271b251b32121307120321071baa16482b361b2b7328132b251b321a6b0b69021303210a087738585b382b380b382538053a8b2a0b260b27052753282b1b351b251b051b32121505310 box21995_14_gram232_run0_eq (box21995_14_gram232_run32_eq)

def box21995_14_gram232 : Tree 12 := .close 43 0x81b5b18585b3b382853281328271b251b32121307120321071baa16482b361b2b7328132b251b321a6b0b69021303210a087738585b382b380b382538053a8b2a0b260b27052753282b1b351b251b051b32121505310
private theorem box21995_14_gram232_checked : box21995_14_gram232.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram231_left = true :=
  Tree.checkToFrom_close_eq box21995_14_gram232_run (by decide +kernel)

private def box21995_14_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram231_right.bind (run row21995Orientation.signs 32 0x721071baa16461b2b2517051b721a6b0b69021307120321071baa087a16480b39083a8b261b260b27052b7327532a0b1b251a6b0b6902130b3103210a0877385a16498b385b382b380b390838053a8b261b260b270527532a0b1b351b251b05121505310))).map Grid.toRows)
private def box21995_14_gram233_run0 : Option (Grid 12) := box21995_14_gram233_run0Rows.map Grid.ofRows
private theorem box21995_14_gram233_run0_eq : (box21995_14_gram231_right.bind (run row21995Orientation.signs 32 0x721071baa16461b2b2517051b721a6b0b69021307120321071baa087a16480b39083a8b261b260b27052b7327532a0b1b251a6b0b6902130b3103210a0877385a16498b385b382b380b390838053a8b261b260b270527532a0b1b351b251b05121505310)) = box21995_14_gram233_run0 := by decide +kernel

private def box21995_14_gram233_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram233_run0.bind (run row21995Orientation.signs 18 0x721071baa16461b2b2517051b721a6b0b69021307120321071baa087a16480b39083a8b2))).map Grid.toRows)
private def box21995_14_gram233_run32 : Option (Grid 12) := box21995_14_gram233_run32Rows.map Grid.ofRows
private theorem box21995_14_gram233_run32_eq : (box21995_14_gram233_run0.bind (run row21995Orientation.signs 18 0x721071baa16461b2b2517051b721a6b0b69021307120321071baa087a16480b39083a8b2)) = box21995_14_gram233_run32 := by decide +kernel

private theorem box21995_14_gram233_run : box21995_14_gram231_right.bind (run row21995Orientation.signs 50 0x721071baa16461b2b2517051b721a6b0b69021307120321071baa087a16480b39083a8b261b260b27052b7327532a0b1b251a6b0b6902130b3103210a0877385a16498b385b382b380b390838053a8b261b260b270527532a0b1b351b251b05121505310) = box21995_14_gram233_run32 :=
  run_from_eq row21995Orientation.signs 32 18 0x721071baa16461b2b2517051b721a6b0b69021307120321071baa087a16480b39083a8b261b260b27052b7327532a0b1b251a6b0b6902130b3103210a0877385a16498b385b382b380b390838053a8b261b260b270527532a0b1b351b251b05121505310 box21995_14_gram233_run0_eq (box21995_14_gram233_run32_eq)

def box21995_14_gram233 : Tree 12 := .close 50 0x721071baa16461b2b2517051b721a6b0b69021307120321071baa087a16480b39083a8b261b260b27052b7327532a0b1b251a6b0b6902130b3103210a0877385a16498b385b382b380b390838053a8b261b260b270527532a0b1b351b251b05121505310
private theorem box21995_14_gram233_checked : box21995_14_gram233.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram231_right = true :=
  Tree.checkToFrom_close_eq box21995_14_gram233_run (by decide +kernel)

def box21995_14_gram231 : Tree 12 := .split 48 0x73b8b73273b8b73273b8b732738575327385a16461b27532a6b0b6907385753260b2b690738560b2753285b1a1b0b69073b8a0879083a8b260b2b7328132b690a187738598b385b382b380b3a8b260b2b690b31082b38253a0b2b351b251b051 0 5 (174418622290075) box21995_14_gram232 box21995_14_gram233
private theorem box21995_14_gram231_checked : box21995_14_gram231.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram230_left = true :=
  Tree.checkToFrom_split_eq box21995_14_gram231_run box21995_14_gram231_left_eq box21995_14_gram231_right_eq box21995_14_gram232_checked box21995_14_gram233_checked

private def box21995_14_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram230_right.bind (run row21995Orientation.signs 32 0x97b873b8b73273b8b73273b8b73273b8b732a6b0b69060b291b0b690a08773859083a8b260b27532b690738598b385b382b380b360b2b321b690b310a0b2b251b051))).map Grid.toRows)
private def box21995_14_gram234_run0 : Option (Grid 12) := box21995_14_gram234_run0Rows.map Grid.ofRows
private theorem box21995_14_gram234_run0_eq : (box21995_14_gram230_right.bind (run row21995Orientation.signs 32 0x97b873b8b73273b8b73273b8b73273b8b732a6b0b69060b291b0b690a08773859083a8b260b27532b690738598b385b382b380b360b2b321b690b310a0b2b251b051)) = box21995_14_gram234_run0 := by decide +kernel

private def box21995_14_gram234_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram234_run0.bind (run row21995Orientation.signs 1 0x97b8))).map Grid.toRows)
private def box21995_14_gram234_run32 : Option (Grid 12) := box21995_14_gram234_run32Rows.map Grid.ofRows
private theorem box21995_14_gram234_run32_eq : (box21995_14_gram234_run0.bind (run row21995Orientation.signs 1 0x97b8)) = box21995_14_gram234_run32 := by decide +kernel

private theorem box21995_14_gram234_run : box21995_14_gram230_right.bind (run row21995Orientation.signs 33 0x97b873b8b73273b8b73273b8b73273b8b732a6b0b69060b291b0b690a08773859083a8b260b27532b690738598b385b382b380b360b2b321b690b310a0b2b251b051) = box21995_14_gram234_run32 :=
  run_from_eq row21995Orientation.signs 32 1 0x97b873b8b73273b8b73273b8b73273b8b732a6b0b69060b291b0b690a08773859083a8b260b27532b690738598b385b382b380b360b2b321b690b310a0b2b251b051 box21995_14_gram234_run0_eq (box21995_14_gram234_run32_eq)

private def box21995_14_gram234_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram234_run32 0 0 0 5 (174418622290075) false).map Grid.toRows)
private def box21995_14_gram234_left : Option (Grid 12) := box21995_14_gram234_leftRows.map Grid.ofRows
private theorem box21995_14_gram234_left_eq : splitChild? row21995Orientation.signs box21995_14_gram234_run32 0 0 0 5 (174418622290075) false = box21995_14_gram234_left := by decide +kernel

private def box21995_14_gram234_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram234_run32 0 0 0 5 (174418622290075) true).map Grid.toRows)
private def box21995_14_gram234_right : Option (Grid 12) := box21995_14_gram234_rightRows.map Grid.ofRows
private theorem box21995_14_gram234_right_eq : splitChild? row21995Orientation.signs box21995_14_gram234_run32 0 0 0 5 (174418622290075) true = box21995_14_gram234_right := by decide +kernel

private def box21995_14_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram234_left.bind (run row21995Orientation.signs 32 0x87b585b3b783b753b382853275328271b251b321732121307120321071ba73b8a197a16482b361b2b7328132b251a6b0b6902130b3103210a087738585b382b380b382538053a8b2a0b260b270527532b351b251b051b321732121505310))).map Grid.toRows)
private def box21995_14_gram235_run0 : Option (Grid 12) := box21995_14_gram235_run0Rows.map Grid.ofRows
private theorem box21995_14_gram235_run0_eq : (box21995_14_gram234_left.bind (run row21995Orientation.signs 32 0x87b585b3b783b753b382853275328271b251b321732121307120321071ba73b8a197a16482b361b2b7328132b251a6b0b6902130b3103210a087738585b382b380b382538053a8b2a0b260b270527532b351b251b051b321732121505310)) = box21995_14_gram235_run0 := by decide +kernel

private def box21995_14_gram235_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram235_run0.bind (run row21995Orientation.signs 15 0x87b585b3b783b753b382853275328271b251b321732121307120321071ba))).map Grid.toRows)
private def box21995_14_gram235_run32 : Option (Grid 12) := box21995_14_gram235_run32Rows.map Grid.ofRows
private theorem box21995_14_gram235_run32_eq : (box21995_14_gram235_run0.bind (run row21995Orientation.signs 15 0x87b585b3b783b753b382853275328271b251b321732121307120321071ba)) = box21995_14_gram235_run32 := by decide +kernel

private theorem box21995_14_gram235_run : box21995_14_gram234_left.bind (run row21995Orientation.signs 47 0x87b585b3b783b753b382853275328271b251b321732121307120321071ba73b8a197a16482b361b2b7328132b251a6b0b6902130b3103210a087738585b382b380b382538053a8b2a0b260b270527532b351b251b051b321732121505310) = box21995_14_gram235_run32 :=
  run_from_eq row21995Orientation.signs 32 15 0x87b585b3b783b753b382853275328271b251b321732121307120321071ba73b8a197a16482b361b2b7328132b251a6b0b6902130b3103210a087738585b382b380b382538053a8b2a0b260b270527532b351b251b051b321732121505310 box21995_14_gram235_run0_eq (box21995_14_gram235_run32_eq)

def box21995_14_gram235 : Tree 12 := .close 47 0x87b585b3b783b753b382853275328271b251b321732121307120321071ba73b8a197a16482b361b2b7328132b251a6b0b6902130b3103210a087738585b382b380b382538053a8b2a0b260b270527532b351b251b051b321732121505310
private theorem box21995_14_gram235_checked : box21995_14_gram235.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram234_left = true :=
  Tree.checkToFrom_close_eq box21995_14_gram235_run (by decide +kernel)

private def box21995_14_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram234_right.bind (run row21995Orientation.signs 32 0xb873b753b3827532b78182713271732171ba73b8a16461b28132b7818271b251b721a6b0b69021307120321071baa087a16482b380b39083a8b261b260b27052b7327532a0b1b251a6b0a1b0b6902130b3103210a197a0877385a16498b385b382b380b390838053a8b261b2a0b260b270527532b351b251b05121505310))).map Grid.toRows)
private def box21995_14_gram236_run0 : Option (Grid 12) := box21995_14_gram236_run0Rows.map Grid.ofRows
private theorem box21995_14_gram236_run0_eq : (box21995_14_gram234_right.bind (run row21995Orientation.signs 32 0xb873b753b3827532b78182713271732171ba73b8a16461b28132b7818271b251b721a6b0b69021307120321071baa087a16482b380b39083a8b261b260b27052b7327532a0b1b251a6b0a1b0b6902130b3103210a197a0877385a16498b385b382b380b390838053a8b261b2a0b260b270527532b351b251b05121505310)) = box21995_14_gram236_run0 := by decide +kernel

private def box21995_14_gram236_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram236_run0.bind (run row21995Orientation.signs 31 0xb873b753b3827532b78182713271732171ba73b8a16461b28132b7818271b251b721a6b0b69021307120321071baa087a16482b380b39083a8b261b260b2))).map Grid.toRows)
private def box21995_14_gram236_run32 : Option (Grid 12) := box21995_14_gram236_run32Rows.map Grid.ofRows
private theorem box21995_14_gram236_run32_eq : (box21995_14_gram236_run0.bind (run row21995Orientation.signs 31 0xb873b753b3827532b78182713271732171ba73b8a16461b28132b7818271b251b721a6b0b69021307120321071baa087a16482b380b39083a8b261b260b2)) = box21995_14_gram236_run32 := by decide +kernel

private theorem box21995_14_gram236_run : box21995_14_gram234_right.bind (run row21995Orientation.signs 63 0xb873b753b3827532b78182713271732171ba73b8a16461b28132b7818271b251b721a6b0b69021307120321071baa087a16482b380b39083a8b261b260b27052b7327532a0b1b251a6b0a1b0b6902130b3103210a197a0877385a16498b385b382b380b390838053a8b261b2a0b260b270527532b351b251b05121505310) = box21995_14_gram236_run32 :=
  run_from_eq row21995Orientation.signs 32 31 0xb873b753b3827532b78182713271732171ba73b8a16461b28132b7818271b251b721a6b0b69021307120321071baa087a16482b380b39083a8b261b260b27052b7327532a0b1b251a6b0a1b0b6902130b3103210a197a0877385a16498b385b382b380b390838053a8b261b2a0b260b270527532b351b251b05121505310 box21995_14_gram236_run0_eq (box21995_14_gram236_run32_eq)

def box21995_14_gram236 : Tree 12 := .close 63 0xb873b753b3827532b78182713271732171ba73b8a16461b28132b7818271b251b721a6b0b69021307120321071baa087a16482b380b39083a8b261b260b27052b7327532a0b1b251a6b0a1b0b6902130b3103210a197a0877385a16498b385b382b380b390838053a8b261b2a0b260b270527532b351b251b05121505310
private theorem box21995_14_gram236_checked : box21995_14_gram236.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram234_right = true :=
  Tree.checkToFrom_close_eq box21995_14_gram236_run (by decide +kernel)

def box21995_14_gram234 : Tree 12 := .split 33 0x97b873b8b73273b8b73273b8b73273b8b732a6b0b69060b291b0b690a08773859083a8b260b27532b690738598b385b382b380b360b2b321b690b310a0b2b251b051 0 5 (174418622290075) box21995_14_gram235 box21995_14_gram236
private theorem box21995_14_gram234_checked : box21995_14_gram234.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram230_right = true :=
  Tree.checkToFrom_split_eq box21995_14_gram234_run box21995_14_gram234_left_eq box21995_14_gram234_right_eq box21995_14_gram235_checked box21995_14_gram236_checked

def box21995_14_gram230 : Tree 12 := .split 16 0x7052753271322130712032107385753221303210213032107385805321505310 1 11 (107170656661913) box21995_14_gram231 box21995_14_gram234
private theorem box21995_14_gram230_checked : box21995_14_gram230.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram228_right = true :=
  Tree.checkToFrom_split_eq box21995_14_gram230_run box21995_14_gram230_left_eq box21995_14_gram230_right_eq box21995_14_gram231_checked box21995_14_gram234_checked

def box21995_14_gram228 : Tree 12 := .split 0 0x0 0 5 (171733176178350) box21995_14_gram229 box21995_14_gram230
private theorem box21995_14_gram228_checked : box21995_14_gram228.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram227_left = true :=
  Tree.checkToFrom_split_eq box21995_14_gram228_run box21995_14_gram228_left_eq box21995_14_gram228_right_eq box21995_14_gram229_checked box21995_14_gram230_checked

private theorem box21995_14_gram237_run : box21995_14_gram227_right.bind (run row21995Orientation.signs 0 0x0) = box21995_14_gram227_right :=
  run_from_zero row21995Orientation.signs 0 box21995_14_gram227_right

private def box21995_14_gram237_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram227_right 0 0 0 5 (171733176178350) false).map Grid.toRows)
private def box21995_14_gram237_left : Option (Grid 12) := box21995_14_gram237_leftRows.map Grid.ofRows
private theorem box21995_14_gram237_left_eq : splitChild? row21995Orientation.signs box21995_14_gram227_right 0 0 0 5 (171733176178350) false = box21995_14_gram237_left := by decide +kernel

private def box21995_14_gram237_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram227_right 0 0 0 5 (171733176178350) true).map Grid.toRows)
private def box21995_14_gram237_right : Option (Grid 12) := box21995_14_gram237_rightRows.map Grid.ofRows
private theorem box21995_14_gram237_right_eq : splitChild? row21995Orientation.signs box21995_14_gram227_right 0 0 0 5 (171733176178350) true = box21995_14_gram237_right := by decide +kernel

private def box21995_14_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram237_left.bind (run row21995Orientation.signs 10 0x3251213053203251213053203210213032102150))).map Grid.toRows)
private def box21995_14_gram238_run0 : Option (Grid 12) := box21995_14_gram238_run0Rows.map Grid.ofRows
private theorem box21995_14_gram238_run0_eq : (box21995_14_gram237_left.bind (run row21995Orientation.signs 10 0x3251213053203251213053203210213032102150)) = box21995_14_gram238_run0 := by decide +kernel

private theorem box21995_14_gram238_run : box21995_14_gram237_left.bind (run row21995Orientation.signs 10 0x3251213053203251213053203210213032102150) = box21995_14_gram238_run0 :=
  box21995_14_gram238_run0_eq

def box21995_14_gram238 : Tree 12 := .close 10 0x3251213053203251213053203210213032102150
private theorem box21995_14_gram238_checked : box21995_14_gram238.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram237_left = true :=
  Tree.checkToFrom_close_eq box21995_14_gram238_run (by decide +kernel)

private def box21995_14_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram237_right.bind (run row21995Orientation.signs 24 0x705275327321b69021307120321073857532713221303210738521303210753221303210213032108053b05121505310))).map Grid.toRows)
private def box21995_14_gram239_run0 : Option (Grid 12) := box21995_14_gram239_run0Rows.map Grid.ofRows
private theorem box21995_14_gram239_run0_eq : (box21995_14_gram237_right.bind (run row21995Orientation.signs 24 0x705275327321b69021307120321073857532713221303210738521303210753221303210213032108053b05121505310)) = box21995_14_gram239_run0 := by decide +kernel

private theorem box21995_14_gram239_run : box21995_14_gram237_right.bind (run row21995Orientation.signs 24 0x705275327321b69021307120321073857532713221303210738521303210753221303210213032108053b05121505310) = box21995_14_gram239_run0 :=
  box21995_14_gram239_run0_eq

private def box21995_14_gram239_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram239_run0 0 0 1 11 (112577021793169) false).map Grid.toRows)
private def box21995_14_gram239_left : Option (Grid 12) := box21995_14_gram239_leftRows.map Grid.ofRows
private theorem box21995_14_gram239_left_eq : splitChild? row21995Orientation.signs box21995_14_gram239_run0 0 0 1 11 (112577021793169) false = box21995_14_gram239_left := by decide +kernel

private def box21995_14_gram239_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram239_run0 0 0 1 11 (112577021793169) true).map Grid.toRows)
private def box21995_14_gram239_right : Option (Grid 12) := box21995_14_gram239_rightRows.map Grid.ofRows
private theorem box21995_14_gram239_right_eq : splitChild? row21995Orientation.signs box21995_14_gram239_run0 0 0 1 11 (112577021793169) true = box21995_14_gram239_right := by decide +kernel

private def box21995_14_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram239_left.bind (run row21995Orientation.signs 28 0xa19797b8a16461b2a6b0b69060b2b690a08773859083a8b260b291b0b69098b382b380b360b2b732b321b690b720b310a0b260b2b251b051))).map Grid.toRows)
private def box21995_14_gram240_run0 : Option (Grid 12) := box21995_14_gram240_run0Rows.map Grid.ofRows
private theorem box21995_14_gram240_run0_eq : (box21995_14_gram239_left.bind (run row21995Orientation.signs 28 0xa19797b8a16461b2a6b0b69060b2b690a08773859083a8b260b291b0b69098b382b380b360b2b732b321b690b720b310a0b260b2b251b051)) = box21995_14_gram240_run0 := by decide +kernel

private theorem box21995_14_gram240_run : box21995_14_gram239_left.bind (run row21995Orientation.signs 28 0xa19797b8a16461b2a6b0b69060b2b690a08773859083a8b260b291b0b69098b382b380b360b2b732b321b690b720b310a0b260b2b251b051) = box21995_14_gram240_run0 :=
  box21995_14_gram240_run0_eq

private def box21995_14_gram240_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram240_run0 0 0 0 5 (174418622290075) false).map Grid.toRows)
private def box21995_14_gram240_left : Option (Grid 12) := box21995_14_gram240_leftRows.map Grid.ofRows
private theorem box21995_14_gram240_left_eq : splitChild? row21995Orientation.signs box21995_14_gram240_run0 0 0 0 5 (174418622290075) false = box21995_14_gram240_left := by decide +kernel

private def box21995_14_gram240_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram240_run0 0 0 0 5 (174418622290075) true).map Grid.toRows)
private def box21995_14_gram240_right : Option (Grid 12) := box21995_14_gram240_rightRows.map Grid.ofRows
private theorem box21995_14_gram240_right_eq : splitChild? row21995Orientation.signs box21995_14_gram240_run0 0 0 0 5 (174418622290075) true = box21995_14_gram240_right := by decide +kernel

private def box21995_14_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram240_left.bind (run row21995Orientation.signs 32 0x71b5b7a471a4a174a16461b2a172b4627532713274b1a2b142b1b781b471b251b721a6b0b690b46021307120321074ba71baa0877385a16485b390b380b3a8b261b260b2b7627052b73275328132a2b1a0b1b2517621b321a6b0a1b0b690b46021303210a0877385a16485b382b380b382538053a8b261b2a0b260b270527532a2b190b1b351b251b051b321732121505310))).map Grid.toRows)
private def box21995_14_gram241_run0 : Option (Grid 12) := box21995_14_gram241_run0Rows.map Grid.ofRows
private theorem box21995_14_gram241_run0_eq : (box21995_14_gram240_left.bind (run row21995Orientation.signs 32 0x71b5b7a471a4a174a16461b2a172b4627532713274b1a2b142b1b781b471b251b721a6b0b690b46021307120321074ba71baa0877385a16485b390b380b3a8b261b260b2b7627052b73275328132a2b1a0b1b2517621b321a6b0a1b0b690b46021303210a0877385a16485b382b380b382538053a8b261b2a0b260b270527532a2b190b1b351b251b051b321732121505310)) = box21995_14_gram241_run0 := by decide +kernel

private def box21995_14_gram241_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram241_run0.bind (run row21995Orientation.signs 32 0x71b5b7a471a4a174a16461b2a172b4627532713274b1a2b142b1b781b471b251b721a6b0b690b46021307120321074ba71baa0877385a16485b390b380b3a8b261b260b2b7627052b73275328132a2b1a0b1))).map Grid.toRows)
private def box21995_14_gram241_run32 : Option (Grid 12) := box21995_14_gram241_run32Rows.map Grid.ofRows
private theorem box21995_14_gram241_run32_eq : (box21995_14_gram241_run0.bind (run row21995Orientation.signs 32 0x71b5b7a471a4a174a16461b2a172b4627532713274b1a2b142b1b781b471b251b721a6b0b690b46021307120321074ba71baa0877385a16485b390b380b3a8b261b260b2b7627052b73275328132a2b1a0b1)) = box21995_14_gram241_run32 := by decide +kernel

private def box21995_14_gram241_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram241_run32.bind (run row21995Orientation.signs 9 0x71b5b7a471a4a174a16461b2a172b4627532))).map Grid.toRows)
private def box21995_14_gram241_run64 : Option (Grid 12) := box21995_14_gram241_run64Rows.map Grid.ofRows
private theorem box21995_14_gram241_run64_eq : (box21995_14_gram241_run32.bind (run row21995Orientation.signs 9 0x71b5b7a471a4a174a16461b2a172b4627532)) = box21995_14_gram241_run64 := by decide +kernel

private theorem box21995_14_gram241_run : box21995_14_gram240_left.bind (run row21995Orientation.signs 73 0x71b5b7a471a4a174a16461b2a172b4627532713274b1a2b142b1b781b471b251b721a6b0b690b46021307120321074ba71baa0877385a16485b390b380b3a8b261b260b2b7627052b73275328132a2b1a0b1b2517621b321a6b0a1b0b690b46021303210a0877385a16485b382b380b382538053a8b261b2a0b260b270527532a2b190b1b351b251b051b321732121505310) = box21995_14_gram241_run64 :=
  run_from_eq row21995Orientation.signs 32 41 0x71b5b7a471a4a174a16461b2a172b4627532713274b1a2b142b1b781b471b251b721a6b0b690b46021307120321074ba71baa0877385a16485b390b380b3a8b261b260b2b7627052b73275328132a2b1a0b1b2517621b321a6b0a1b0b690b46021303210a0877385a16485b382b380b382538053a8b261b2a0b260b270527532a2b190b1b351b251b051b321732121505310 box21995_14_gram241_run0_eq (run_from_eq row21995Orientation.signs 32 9 0x71b5b7a471a4a174a16461b2a172b4627532713274b1a2b142b1b781b471b251b721a6b0b690b46021307120321074ba71baa0877385a16485b390b380b3a8b261b260b2b7627052b73275328132a2b1a0b1 box21995_14_gram241_run32_eq (box21995_14_gram241_run64_eq))

def box21995_14_gram241 : Tree 12 := .close 73 0x71b5b7a471a4a174a16461b2a172b4627532713274b1a2b142b1b781b471b251b721a6b0b690b46021307120321074ba71baa0877385a16485b390b380b3a8b261b260b2b7627052b73275328132a2b1a0b1b2517621b321a6b0a1b0b690b46021303210a0877385a16485b382b380b382538053a8b261b2a0b260b270527532a2b190b1b351b251b051b321732121505310
private theorem box21995_14_gram241_checked : box21995_14_gram241.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram240_left = true :=
  Tree.checkToFrom_close_eq box21995_14_gram241_run (by decide +kernel)

private def box21995_14_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram240_right.bind (run row21995Orientation.signs 32 0xb083b38280328271b25171baa16482b3b781b721a6b0b69021307120321071baa087a16480b39083a8b261b260b27052b73275328132a2b1a0b1a091b251a6b091b0b6902130b3103210a0877385a16485b382b380b3908382538053a8b261b2a0b260b2b351b251b05121505310))).map Grid.toRows)
private def box21995_14_gram242_run0 : Option (Grid 12) := box21995_14_gram242_run0Rows.map Grid.ofRows
private theorem box21995_14_gram242_run0_eq : (box21995_14_gram240_right.bind (run row21995Orientation.signs 32 0xb083b38280328271b25171baa16482b3b781b721a6b0b69021307120321071baa087a16480b39083a8b261b260b27052b73275328132a2b1a0b1a091b251a6b091b0b6902130b3103210a0877385a16485b382b380b3908382538053a8b261b2a0b260b2b351b251b05121505310)) = box21995_14_gram242_run0 := by decide +kernel

private def box21995_14_gram242_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram242_run0.bind (run row21995Orientation.signs 23 0xb083b38280328271b25171baa16482b3b781b721a6b0b69021307120321071baa087a16480b39083a8b261b260b2))).map Grid.toRows)
private def box21995_14_gram242_run32 : Option (Grid 12) := box21995_14_gram242_run32Rows.map Grid.ofRows
private theorem box21995_14_gram242_run32_eq : (box21995_14_gram242_run0.bind (run row21995Orientation.signs 23 0xb083b38280328271b25171baa16482b3b781b721a6b0b69021307120321071baa087a16480b39083a8b261b260b2)) = box21995_14_gram242_run32 := by decide +kernel

private theorem box21995_14_gram242_run : box21995_14_gram240_right.bind (run row21995Orientation.signs 55 0xb083b38280328271b25171baa16482b3b781b721a6b0b69021307120321071baa087a16480b39083a8b261b260b27052b73275328132a2b1a0b1a091b251a6b091b0b6902130b3103210a0877385a16485b382b380b3908382538053a8b261b2a0b260b2b351b251b05121505310) = box21995_14_gram242_run32 :=
  run_from_eq row21995Orientation.signs 32 23 0xb083b38280328271b25171baa16482b3b781b721a6b0b69021307120321071baa087a16480b39083a8b261b260b27052b73275328132a2b1a0b1a091b251a6b091b0b6902130b3103210a0877385a16485b382b380b3908382538053a8b261b2a0b260b2b351b251b05121505310 box21995_14_gram242_run0_eq (box21995_14_gram242_run32_eq)

def box21995_14_gram242 : Tree 12 := .close 55 0xb083b38280328271b25171baa16482b3b781b721a6b0b69021307120321071baa087a16480b39083a8b261b260b27052b73275328132a2b1a0b1a091b251a6b091b0b6902130b3103210a0877385a16485b382b380b3908382538053a8b261b2a0b260b2b351b251b05121505310
private theorem box21995_14_gram242_checked : box21995_14_gram242.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram240_right = true :=
  Tree.checkToFrom_close_eq box21995_14_gram242_run (by decide +kernel)

def box21995_14_gram240 : Tree 12 := .split 28 0xa19797b8a16461b2a6b0b69060b2b690a08773859083a8b260b291b0b69098b382b380b360b2b732b321b690b720b310a0b260b2b251b051 0 5 (174418622290075) box21995_14_gram241 box21995_14_gram242
private theorem box21995_14_gram240_checked : box21995_14_gram240.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram239_left = true :=
  Tree.checkToFrom_split_eq box21995_14_gram240_run box21995_14_gram240_left_eq box21995_14_gram240_right_eq box21995_14_gram241_checked box21995_14_gram242_checked

private def box21995_14_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram239_right.bind (run row21995Orientation.signs 32 0x71ba73b8a187a087a164a0b1a8917051b721a6b071baa197a087a164b7327532a0b1a891a6b071ba97b873b8a197a087a164b732a0b1a891a6b071ba97b873b8a197a097a164b732a0b1a6b097b873b8a097a16461b2b732a0b1a091a6b0b69097b873b8a197a097a16461b260b2b732a091a6b0b69097b873b8a097a16461b260b2b732a091a6b0b69097b873b8a097a16461b260b2b732a091a6b0b69097b873b8a097a16461b260b2b732a6b0b69097b873b8a09760b2b732b69097b873b8a087738598b382b380b360b2b732b32191b0b690b720b310a0b260b290b1b251b051))).map Grid.toRows)
private def box21995_14_gram243_run0 : Option (Grid 12) := box21995_14_gram243_run0Rows.map Grid.ofRows
private theorem box21995_14_gram243_run0_eq : (box21995_14_gram239_right.bind (run row21995Orientation.signs 32 0x71ba73b8a187a087a164a0b1a8917051b721a6b071baa197a087a164b7327532a0b1a891a6b071ba97b873b8a197a087a164b732a0b1a891a6b071ba97b873b8a197a097a164b732a0b1a6b097b873b8a097a16461b2b732a0b1a091a6b0b69097b873b8a197a097a16461b260b2b732a091a6b0b69097b873b8a097a16461b260b2b732a091a6b0b69097b873b8a097a16461b260b2b732a091a6b0b69097b873b8a097a16461b260b2b732a6b0b69097b873b8a09760b2b732b69097b873b8a087738598b382b380b360b2b732b32191b0b690b720b310a0b260b290b1b251b051)) = box21995_14_gram243_run0 := by decide +kernel

private def box21995_14_gram243_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram243_run0.bind (run row21995Orientation.signs 32 0x71ba73b8a187a087a164a0b1a8917051b721a6b071baa197a087a164b7327532a0b1a891a6b071ba97b873b8a197a087a164b732a0b1a891a6b071ba97b873b8a197a097a164b732a0b1a6b097b873b8a097a16461b2b732a0b1a091a6b0b69097b873b8a197a097a16461b260b2b732a091a6b0b69097b873b8a097a16461b260b2b732a091a6b0b69097b873b8a097a16461b260b2b732a091a6b0b69097b873b8))).map Grid.toRows)
private def box21995_14_gram243_run32 : Option (Grid 12) := box21995_14_gram243_run32Rows.map Grid.ofRows
private theorem box21995_14_gram243_run32_eq : (box21995_14_gram243_run0.bind (run row21995Orientation.signs 32 0x71ba73b8a187a087a164a0b1a8917051b721a6b071baa197a087a164b7327532a0b1a891a6b071ba97b873b8a197a087a164b732a0b1a891a6b071ba97b873b8a197a097a164b732a0b1a6b097b873b8a097a16461b2b732a0b1a091a6b0b69097b873b8a197a097a16461b260b2b732a091a6b0b69097b873b8a097a16461b260b2b732a091a6b0b69097b873b8a097a16461b260b2b732a091a6b0b69097b873b8)) = box21995_14_gram243_run32 := by decide +kernel

private def box21995_14_gram243_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram243_run32.bind (run row21995Orientation.signs 32 0x71ba73b8a187a087a164a0b1a8917051b721a6b071baa197a087a164b7327532a0b1a891a6b071ba97b873b8a197a087a164b732a0b1a891a6b071ba97b873b8a197a097a164b732a0b1a6b097b873b8a097a16461b2b732a0b1a091a6b0b69097b8))).map Grid.toRows)
private def box21995_14_gram243_run64 : Option (Grid 12) := box21995_14_gram243_run64Rows.map Grid.ofRows
private theorem box21995_14_gram243_run64_eq : (box21995_14_gram243_run32.bind (run row21995Orientation.signs 32 0x71ba73b8a187a087a164a0b1a8917051b721a6b071baa197a087a164b7327532a0b1a891a6b071ba97b873b8a197a087a164b732a0b1a891a6b071ba97b873b8a197a097a164b732a0b1a6b097b873b8a097a16461b2b732a0b1a091a6b0b69097b8)) = box21995_14_gram243_run64 := by decide +kernel

private def box21995_14_gram243_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram243_run64.bind (run row21995Orientation.signs 17 0x71ba73b8a187a087a164a0b1a8917051b721a6b071baa197a087a164b7327532a0b1))).map Grid.toRows)
private def box21995_14_gram243_run96 : Option (Grid 12) := box21995_14_gram243_run96Rows.map Grid.ofRows
private theorem box21995_14_gram243_run96_eq : (box21995_14_gram243_run64.bind (run row21995Orientation.signs 17 0x71ba73b8a187a087a164a0b1a8917051b721a6b071baa197a087a164b7327532a0b1)) = box21995_14_gram243_run96 := by decide +kernel

private theorem box21995_14_gram243_run : box21995_14_gram239_right.bind (run row21995Orientation.signs 113 0x71ba73b8a187a087a164a0b1a8917051b721a6b071baa197a087a164b7327532a0b1a891a6b071ba97b873b8a197a087a164b732a0b1a891a6b071ba97b873b8a197a097a164b732a0b1a6b097b873b8a097a16461b2b732a0b1a091a6b0b69097b873b8a197a097a16461b260b2b732a091a6b0b69097b873b8a097a16461b260b2b732a091a6b0b69097b873b8a097a16461b260b2b732a091a6b0b69097b873b8a097a16461b260b2b732a6b0b69097b873b8a09760b2b732b69097b873b8a087738598b382b380b360b2b732b32191b0b690b720b310a0b260b290b1b251b051) = box21995_14_gram243_run96 :=
  run_from_eq row21995Orientation.signs 32 81 0x71ba73b8a187a087a164a0b1a8917051b721a6b071baa197a087a164b7327532a0b1a891a6b071ba97b873b8a197a087a164b732a0b1a891a6b071ba97b873b8a197a097a164b732a0b1a6b097b873b8a097a16461b2b732a0b1a091a6b0b69097b873b8a197a097a16461b260b2b732a091a6b0b69097b873b8a097a16461b260b2b732a091a6b0b69097b873b8a097a16461b260b2b732a091a6b0b69097b873b8a097a16461b260b2b732a6b0b69097b873b8a09760b2b732b69097b873b8a087738598b382b380b360b2b732b32191b0b690b720b310a0b260b290b1b251b051 box21995_14_gram243_run0_eq (run_from_eq row21995Orientation.signs 32 49 0x71ba73b8a187a087a164a0b1a8917051b721a6b071baa197a087a164b7327532a0b1a891a6b071ba97b873b8a197a087a164b732a0b1a891a6b071ba97b873b8a197a097a164b732a0b1a6b097b873b8a097a16461b2b732a0b1a091a6b0b69097b873b8a197a097a16461b260b2b732a091a6b0b69097b873b8a097a16461b260b2b732a091a6b0b69097b873b8a097a16461b260b2b732a091a6b0b69097b873b8 box21995_14_gram243_run32_eq (run_from_eq row21995Orientation.signs 32 17 0x71ba73b8a187a087a164a0b1a8917051b721a6b071baa197a087a164b7327532a0b1a891a6b071ba97b873b8a197a087a164b732a0b1a891a6b071ba97b873b8a197a097a164b732a0b1a6b097b873b8a097a16461b2b732a0b1a091a6b0b69097b8 box21995_14_gram243_run64_eq (box21995_14_gram243_run96_eq)))

private def box21995_14_gram243_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram243_run96 0 0 0 5 (174418622290075) false).map Grid.toRows)
private def box21995_14_gram243_left : Option (Grid 12) := box21995_14_gram243_leftRows.map Grid.ofRows
private theorem box21995_14_gram243_left_eq : splitChild? row21995Orientation.signs box21995_14_gram243_run96 0 0 0 5 (174418622290075) false = box21995_14_gram243_left := by decide +kernel

private def box21995_14_gram243_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram243_run96 0 0 0 5 (174418622290075) true).map Grid.toRows)
private def box21995_14_gram243_right : Option (Grid 12) := box21995_14_gram243_rightRows.map Grid.ofRows
private theorem box21995_14_gram243_right_eq : splitChild? row21995Orientation.signs box21995_14_gram243_run96 0 0 0 5 (174418622290075) true = box21995_14_gram243_right := by decide +kernel

private def box21995_14_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram243_left.bind (run row21995Orientation.signs 32 0xa187a875a164a8b385b361b2b382a872a37275328132a5b1a3b1a2b18271b251b321a6b0a1b0b690813021307120321071baa1877385a16485b382b380b38053a8b261b260b2a0727532a2b1a0b190b1b781b351b251b051b721b321a6b021505310))).map Grid.toRows)
private def box21995_14_gram244_run0 : Option (Grid 12) := box21995_14_gram244_run0Rows.map Grid.ofRows
private theorem box21995_14_gram244_run0_eq : (box21995_14_gram243_left.bind (run row21995Orientation.signs 32 0xa187a875a164a8b385b361b2b382a872a37275328132a5b1a3b1a2b18271b251b321a6b0a1b0b690813021307120321071baa1877385a16485b382b380b38053a8b261b260b2a0727532a2b1a0b190b1b781b351b251b051b721b321a6b021505310)) = box21995_14_gram244_run0 := by decide +kernel

private def box21995_14_gram244_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram244_run0.bind (run row21995Orientation.signs 17 0xa187a875a164a8b385b361b2b382a872a37275328132a5b1a3b1a2b18271b251b321))).map Grid.toRows)
private def box21995_14_gram244_run32 : Option (Grid 12) := box21995_14_gram244_run32Rows.map Grid.ofRows
private theorem box21995_14_gram244_run32_eq : (box21995_14_gram244_run0.bind (run row21995Orientation.signs 17 0xa187a875a164a8b385b361b2b382a872a37275328132a5b1a3b1a2b18271b251b321)) = box21995_14_gram244_run32 := by decide +kernel

private theorem box21995_14_gram244_run : box21995_14_gram243_left.bind (run row21995Orientation.signs 49 0xa187a875a164a8b385b361b2b382a872a37275328132a5b1a3b1a2b18271b251b321a6b0a1b0b690813021307120321071baa1877385a16485b382b380b38053a8b261b260b2a0727532a2b1a0b190b1b781b351b251b051b721b321a6b021505310) = box21995_14_gram244_run32 :=
  run_from_eq row21995Orientation.signs 32 17 0xa187a875a164a8b385b361b2b382a872a37275328132a5b1a3b1a2b18271b251b321a6b0a1b0b690813021307120321071baa1877385a16485b382b380b38053a8b261b260b2a0727532a2b1a0b190b1b781b351b251b051b721b321a6b021505310 box21995_14_gram244_run0_eq (box21995_14_gram244_run32_eq)

def box21995_14_gram244 : Tree 12 := .close 49 0xa187a875a164a8b385b361b2b382a872a37275328132a5b1a3b1a2b18271b251b321a6b0a1b0b690813021307120321071baa1877385a16485b382b380b38053a8b261b260b2a0727532a2b1a0b190b1b781b351b251b051b721b321a6b021505310
private theorem box21995_14_gram244_checked : box21995_14_gram244.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram243_left = true :=
  Tree.checkToFrom_close_eq box21995_14_gram244_run (by decide +kernel)

private def box21995_14_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram243_right.bind (run row21995Orientation.signs 22 0xb1a7a187a16461b2b781b251b721a6b0b69021307120321071baa16460b2a072a2b1b251b051b721a6b02150))).map Grid.toRows)
private def box21995_14_gram245_run0 : Option (Grid 12) := box21995_14_gram245_run0Rows.map Grid.ofRows
private theorem box21995_14_gram245_run0_eq : (box21995_14_gram243_right.bind (run row21995Orientation.signs 22 0xb1a7a187a16461b2b781b251b721a6b0b69021307120321071baa16460b2a072a2b1b251b051b721a6b02150)) = box21995_14_gram245_run0 := by decide +kernel

private theorem box21995_14_gram245_run : box21995_14_gram243_right.bind (run row21995Orientation.signs 22 0xb1a7a187a16461b2b781b251b721a6b0b69021307120321071baa16460b2a072a2b1b251b051b721a6b02150) = box21995_14_gram245_run0 :=
  box21995_14_gram245_run0_eq

def box21995_14_gram245 : Tree 12 := .close 22 0xb1a7a187a16461b2b781b251b721a6b0b69021307120321071baa16460b2a072a2b1b251b051b721a6b02150
private theorem box21995_14_gram245_checked : box21995_14_gram245.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram243_right = true :=
  Tree.checkToFrom_close_eq box21995_14_gram245_run (by decide +kernel)

def box21995_14_gram243 : Tree 12 := .split 113 0x71ba73b8a187a087a164a0b1a8917051b721a6b071baa197a087a164b7327532a0b1a891a6b071ba97b873b8a197a087a164b732a0b1a891a6b071ba97b873b8a197a097a164b732a0b1a6b097b873b8a097a16461b2b732a0b1a091a6b0b69097b873b8a197a097a16461b260b2b732a091a6b0b69097b873b8a097a16461b260b2b732a091a6b0b69097b873b8a097a16461b260b2b732a091a6b0b69097b873b8a097a16461b260b2b732a6b0b69097b873b8a09760b2b732b69097b873b8a087738598b382b380b360b2b732b32191b0b690b720b310a0b260b290b1b251b051 0 5 (174418622290075) box21995_14_gram244 box21995_14_gram245
private theorem box21995_14_gram243_checked : box21995_14_gram243.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram239_right = true :=
  Tree.checkToFrom_split_eq box21995_14_gram243_run box21995_14_gram243_left_eq box21995_14_gram243_right_eq box21995_14_gram244_checked box21995_14_gram245_checked

def box21995_14_gram239 : Tree 12 := .split 24 0x705275327321b69021307120321073857532713221303210738521303210753221303210213032108053b05121505310 1 11 (112577021793169) box21995_14_gram240 box21995_14_gram243
private theorem box21995_14_gram239_checked : box21995_14_gram239.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram237_right = true :=
  Tree.checkToFrom_split_eq box21995_14_gram239_run box21995_14_gram239_left_eq box21995_14_gram239_right_eq box21995_14_gram240_checked box21995_14_gram243_checked

def box21995_14_gram237 : Tree 12 := .split 0 0x0 0 5 (171733176178350) box21995_14_gram238 box21995_14_gram239
private theorem box21995_14_gram237_checked : box21995_14_gram237.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram227_right = true :=
  Tree.checkToFrom_split_eq box21995_14_gram237_run box21995_14_gram237_left_eq box21995_14_gram237_right_eq box21995_14_gram238_checked box21995_14_gram239_checked

def box21995_14_gram227 : Tree 12 := .split 8 0x21307053321073857032325021505310 1 11 (109873839227541) box21995_14_gram228 box21995_14_gram237
theorem box21995_14_gram227_checked : box21995_14_gram227.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram226_left = true :=
  Tree.checkToFrom_split_eq box21995_14_gram227_run box21995_14_gram227_left_eq box21995_14_gram227_right_eq box21995_14_gram228_checked box21995_14_gram237_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
