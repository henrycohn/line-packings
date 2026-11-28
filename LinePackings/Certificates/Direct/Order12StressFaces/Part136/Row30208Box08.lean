module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30208Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30208Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30208 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30208_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30208Pattern row30208Cuts (206743370393976, 207482242207841)))).map Grid.toRows)
private def box30208_8_start : Option (Grid 12) := box30208_8_startRows.map Grid.ofRows
private theorem box30208_8_start_eq : (some (angleStart row30208Pattern row30208Cuts (206743370393976, 207482242207841))) = box30208_8_start := by decide +kernel

private def box30208_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_8_start.bind (run row30208Orientation.signs 32 0x82b5a1b571b5b2a5807393b1612087ba85ba71ba21ba75a885b7ba87a3876087a1b582a571a5a6837683b073807387ba75ba75a885b7a3b7ba87a1b587ba75a8b3a8a9b7a3b7ba87619487b3))).map Grid.toRows)
private def box30208_8_gram0_run0 : Option (Grid 12) := box30208_8_gram0_run0Rows.map Grid.ofRows
private theorem box30208_8_gram0_run0_eq : (box30208_8_start.bind (run row30208Orientation.signs 32 0x82b5a1b571b5b2a5807393b1612087ba85ba71ba21ba75a885b7ba87a3876087a1b582a571a5a6837683b073807387ba75ba75a885b7a3b7ba87a1b587ba75a8b3a8a9b7a3b7ba87619487b3)) = box30208_8_gram0_run0 := by decide +kernel

private def box30208_8_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_8_gram0_run0.bind (run row30208Orientation.signs 6 0x82b5a1b571b5b2a5807393b1))).map Grid.toRows)
private def box30208_8_gram0_run32 : Option (Grid 12) := box30208_8_gram0_run32Rows.map Grid.ofRows
private theorem box30208_8_gram0_run32_eq : (box30208_8_gram0_run0.bind (run row30208Orientation.signs 6 0x82b5a1b571b5b2a5807393b1)) = box30208_8_gram0_run32 := by decide +kernel

private theorem box30208_8_gram0_run : box30208_8_start.bind (run row30208Orientation.signs 38 0x82b5a1b571b5b2a5807393b1612087ba85ba71ba21ba75a885b7ba87a3876087a1b582a571a5a6837683b073807387ba75ba75a885b7a3b7ba87a1b587ba75a8b3a8a9b7a3b7ba87619487b3) = box30208_8_gram0_run32 :=
  run_from_eq row30208Orientation.signs 32 6 0x82b5a1b571b5b2a5807393b1612087ba85ba71ba21ba75a885b7ba87a3876087a1b582a571a5a6837683b073807387ba75ba75a885b7a3b7ba87a1b587ba75a8b3a8a9b7a3b7ba87619487b3 box30208_8_gram0_run0_eq (box30208_8_gram0_run32_eq)

private def box30208_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_8_gram0_run32 0 0 8 9 (123144029708546) false).map Grid.toRows)
private def box30208_8_gram0_left : Option (Grid 12) := box30208_8_gram0_leftRows.map Grid.ofRows
private theorem box30208_8_gram0_left_eq : splitChild? row30208Orientation.signs box30208_8_gram0_run32 0 0 8 9 (123144029708546) false = box30208_8_gram0_left := by decide +kernel

private def box30208_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_8_gram0_run32 0 0 8 9 (123144029708546) true).map Grid.toRows)
private def box30208_8_gram0_right : Option (Grid 12) := box30208_8_gram0_rightRows.map Grid.ofRows
private theorem box30208_8_gram0_right_eq : splitChild? row30208Orientation.signs box30208_8_gram0_run32 0 0 8 9 (123144029708546) true = box30208_8_gram0_right := by decide +kernel

private def box30208_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_8_gram0_left.bind (run row30208Orientation.signs 19 0x71ba21baa186b071612021ba92a882a6a186b498a697718661a498ba81b9a9b8a6978194a984))).map Grid.toRows)
private def box30208_8_gram1_run0 : Option (Grid 12) := box30208_8_gram1_run0Rows.map Grid.ofRows
private theorem box30208_8_gram1_run0_eq : (box30208_8_gram0_left.bind (run row30208Orientation.signs 19 0x71ba21baa186b071612021ba92a882a6a186b498a697718661a498ba81b9a9b8a6978194a984)) = box30208_8_gram1_run0 := by decide +kernel

private theorem box30208_8_gram1_run : box30208_8_gram0_left.bind (run row30208Orientation.signs 19 0x71ba21baa186b071612021ba92a882a6a186b498a697718661a498ba81b9a9b8a6978194a984) = box30208_8_gram1_run0 :=
  box30208_8_gram1_run0_eq

private def box30208_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_8_gram1_run0 0 0 3 9 (-96292306807079) false).map Grid.toRows)
private def box30208_8_gram1_left : Option (Grid 12) := box30208_8_gram1_leftRows.map Grid.ofRows
private theorem box30208_8_gram1_left_eq : splitChild? row30208Orientation.signs box30208_8_gram1_run0 0 0 3 9 (-96292306807079) false = box30208_8_gram1_left := by decide +kernel

private def box30208_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_8_gram1_run0 0 0 3 9 (-96292306807079) true).map Grid.toRows)
private def box30208_8_gram1_right : Option (Grid 12) := box30208_8_gram1_rightRows.map Grid.ofRows
private theorem box30208_8_gram1_right_eq : splitChild? row30208Orientation.signs box30208_8_gram1_run0 0 0 3 9 (-96292306807079) true = box30208_8_gram1_right := by decide +kernel

private def box30208_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_8_gram1_left.bind (run row30208Orientation.signs 14 0xb31031b93196b083b3a293b1b3916130312032baa39731973296b391))).map Grid.toRows)
private def box30208_8_gram2_run0 : Option (Grid 12) := box30208_8_gram2_run0Rows.map Grid.ofRows
private theorem box30208_8_gram2_run0_eq : (box30208_8_gram1_left.bind (run row30208Orientation.signs 14 0xb31031b93196b083b3a293b1b3916130312032baa39731973296b391)) = box30208_8_gram2_run0 := by decide +kernel

private theorem box30208_8_gram2_run : box30208_8_gram1_left.bind (run row30208Orientation.signs 14 0xb31031b93196b083b3a293b1b3916130312032baa39731973296b391) = box30208_8_gram2_run0 :=
  box30208_8_gram2_run0_eq

def box30208_8_gram2 : Tree 12 := .close 14 0xb31031b93196b083b3a293b1b3916130312032baa39731973296b391
private theorem box30208_8_gram2_checked : box30208_8_gram2.checkToFrom row30208Orientation.signs (fun _ => false) box30208_8_gram1_left = true :=
  Tree.checkToFrom_close_eq box30208_8_gram2_run (by decide +kernel)

private def box30208_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_8_gram1_right.bind (run row30208Orientation.signs 32 0x10a550a2a062506265a1a041612060a8a697a197a98661a4a06398b140b17691b071a641a0417120612071ba60a8a69781a6729661a4a16440b17691a681b071a0417120612071ba92a860a881b7a0b7a197729661a4b07240b1a681b071a04182707120612071ba92a872a8a1b781b721b7619782a640b1b0718270712072a8a697608772967693))).map Grid.toRows)
private def box30208_8_gram3_run0 : Option (Grid 12) := box30208_8_gram3_run0Rows.map Grid.ofRows
private theorem box30208_8_gram3_run0_eq : (box30208_8_gram1_right.bind (run row30208Orientation.signs 32 0x10a550a2a062506265a1a041612060a8a697a197a98661a4a06398b140b17691b071a641a0417120612071ba60a8a69781a6729661a4a16440b17691a681b071a0417120612071ba92a860a881b7a0b7a197729661a4b07240b1a681b071a04182707120612071ba92a872a8a1b781b721b7619782a640b1b0718270712072a8a697608772967693)) = box30208_8_gram3_run0 := by decide +kernel

private def box30208_8_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_8_gram3_run0.bind (run row30208Orientation.signs 32 0x10a550a2a062506265a1a041612060a8a697a197a98661a4a06398b140b17691b071a641a0417120612071ba60a8a69781a6729661a4a16440b17691a681b071a0417120612071ba))).map Grid.toRows)
private def box30208_8_gram3_run32 : Option (Grid 12) := box30208_8_gram3_run32Rows.map Grid.ofRows
private theorem box30208_8_gram3_run32_eq : (box30208_8_gram3_run0.bind (run row30208Orientation.signs 32 0x10a550a2a062506265a1a041612060a8a697a197a98661a4a06398b140b17691b071a641a0417120612071ba60a8a69781a6729661a4a16440b17691a681b071a0417120612071ba)) = box30208_8_gram3_run32 := by decide +kernel

private def box30208_8_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_8_gram3_run32.bind (run row30208Orientation.signs 4 0x10a550a2a0625062))).map Grid.toRows)
private def box30208_8_gram3_run64 : Option (Grid 12) := box30208_8_gram3_run64Rows.map Grid.ofRows
private theorem box30208_8_gram3_run64_eq : (box30208_8_gram3_run32.bind (run row30208Orientation.signs 4 0x10a550a2a0625062)) = box30208_8_gram3_run64 := by decide +kernel

private theorem box30208_8_gram3_run : box30208_8_gram1_right.bind (run row30208Orientation.signs 68 0x10a550a2a062506265a1a041612060a8a697a197a98661a4a06398b140b17691b071a641a0417120612071ba60a8a69781a6729661a4a16440b17691a681b071a0417120612071ba92a860a881b7a0b7a197729661a4b07240b1a681b071a04182707120612071ba92a872a8a1b781b721b7619782a640b1b0718270712072a8a697608772967693) = box30208_8_gram3_run64 :=
  run_from_eq row30208Orientation.signs 32 36 0x10a550a2a062506265a1a041612060a8a697a197a98661a4a06398b140b17691b071a641a0417120612071ba60a8a69781a6729661a4a16440b17691a681b071a0417120612071ba92a860a881b7a0b7a197729661a4b07240b1a681b071a04182707120612071ba92a872a8a1b781b721b7619782a640b1b0718270712072a8a697608772967693 box30208_8_gram3_run0_eq (run_from_eq row30208Orientation.signs 32 4 0x10a550a2a062506265a1a041612060a8a697a197a98661a4a06398b140b17691b071a641a0417120612071ba60a8a69781a6729661a4a16440b17691a681b071a0417120612071ba box30208_8_gram3_run32_eq (box30208_8_gram3_run64_eq))

def box30208_8_gram3 : Tree 12 := .close 68 0x10a550a2a062506265a1a041612060a8a697a197a98661a4a06398b140b17691b071a641a0417120612071ba60a8a69781a6729661a4a16440b17691a681b071a0417120612071ba92a860a881b7a0b7a197729661a4b07240b1a681b071a04182707120612071ba92a872a8a1b781b721b7619782a640b1b0718270712072a8a697608772967693
private theorem box30208_8_gram3_checked : box30208_8_gram3.checkToFrom row30208Orientation.signs (fun _ => false) box30208_8_gram1_right = true :=
  Tree.checkToFrom_close_eq box30208_8_gram3_run (by decide +kernel)

def box30208_8_gram1 : Tree 12 := .split 19 0x71ba21baa186b071612021ba92a882a6a186b498a697718661a498ba81b9a9b8a6978194a984 3 9 (-96292306807079) box30208_8_gram2 box30208_8_gram3
private theorem box30208_8_gram1_checked : box30208_8_gram1.checkToFrom row30208Orientation.signs (fun _ => false) box30208_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box30208_8_gram1_run box30208_8_gram1_left_eq box30208_8_gram1_right_eq box30208_8_gram2_checked box30208_8_gram3_checked

private def box30208_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_8_gram0_right.bind (run row30208Orientation.signs 30 0x21b7a687b4876087729661a476917491a681612071ba81b7a197a6b1712021b7a1976197712072a87296928682a6a697a68760877698a697a9879386))).map Grid.toRows)
private def box30208_8_gram4_run0 : Option (Grid 12) := box30208_8_gram4_run0Rows.map Grid.ofRows
private theorem box30208_8_gram4_run0_eq : (box30208_8_gram0_right.bind (run row30208Orientation.signs 30 0x21b7a687b4876087729661a476917491a681612071ba81b7a197a6b1712021b7a1976197712072a87296928682a6a697a68760877698a697a9879386)) = box30208_8_gram4_run0 := by decide +kernel

private theorem box30208_8_gram4_run : box30208_8_gram0_right.bind (run row30208Orientation.signs 30 0x21b7a687b4876087729661a476917491a681612071ba81b7a197a6b1712021b7a1976197712072a87296928682a6a697a68760877698a697a9879386) = box30208_8_gram4_run0 :=
  box30208_8_gram4_run0_eq

private def box30208_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_8_gram4_run0 0 0 3 9 (-74781997946546) false).map Grid.toRows)
private def box30208_8_gram4_left : Option (Grid 12) := box30208_8_gram4_leftRows.map Grid.ofRows
private theorem box30208_8_gram4_left_eq : splitChild? row30208Orientation.signs box30208_8_gram4_run0 0 0 3 9 (-74781997946546) false = box30208_8_gram4_left := by decide +kernel

private def box30208_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30208Orientation.signs box30208_8_gram4_run0 0 0 3 9 (-74781997946546) true).map Grid.toRows)
private def box30208_8_gram4_right : Option (Grid 12) := box30208_8_gram4_rightRows.map Grid.ofRows
private theorem box30208_8_gram4_right_eq : splitChild? row30208Orientation.signs box30208_8_gram4_run0 0 0 3 9 (-74781997946546) true = box30208_8_gram4_right := by decide +kernel

private def box30208_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_8_gram4_left.bind (run row30208Orientation.signs 32 0x631031bab3a7a397319661a4a96360a29361a051a641612031b750b7a697319761a460a250a2a06260327691a0416130712071ba31b73197a68732a672969286a164a063603240b17691a681b071a0416130712081ba71ba31b721b7a397a1973197608782a67296329661a4b49340b17691b07171206120))).map Grid.toRows)
private def box30208_8_gram5_run0 : Option (Grid 12) := box30208_8_gram5_run0Rows.map Grid.ofRows
private theorem box30208_8_gram5_run0_eq : (box30208_8_gram4_left.bind (run row30208Orientation.signs 32 0x631031bab3a7a397319661a4a96360a29361a051a641612031b750b7a697319761a460a250a2a06260327691a0416130712071ba31b73197a68732a672969286a164a063603240b17691a681b071a0416130712081ba71ba31b721b7a397a1973197608782a67296329661a4b49340b17691b07171206120)) = box30208_8_gram5_run0 := by decide +kernel

private def box30208_8_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_8_gram5_run0.bind (run row30208Orientation.signs 28 0x631031bab3a7a397319661a4a96360a29361a051a641612031b750b7a697319761a460a250a2a06260327691a0416130712071ba31b73197))).map Grid.toRows)
private def box30208_8_gram5_run32 : Option (Grid 12) := box30208_8_gram5_run32Rows.map Grid.ofRows
private theorem box30208_8_gram5_run32_eq : (box30208_8_gram5_run0.bind (run row30208Orientation.signs 28 0x631031bab3a7a397319661a4a96360a29361a051a641612031b750b7a697319761a460a250a2a06260327691a0416130712071ba31b73197)) = box30208_8_gram5_run32 := by decide +kernel

private theorem box30208_8_gram5_run : box30208_8_gram4_left.bind (run row30208Orientation.signs 60 0x631031bab3a7a397319661a4a96360a29361a051a641612031b750b7a697319761a460a250a2a06260327691a0416130712071ba31b73197a68732a672969286a164a063603240b17691a681b071a0416130712081ba71ba31b721b7a397a1973197608782a67296329661a4b49340b17691b07171206120) = box30208_8_gram5_run32 :=
  run_from_eq row30208Orientation.signs 32 28 0x631031bab3a7a397319661a4a96360a29361a051a641612031b750b7a697319761a460a250a2a06260327691a0416130712071ba31b73197a68732a672969286a164a063603240b17691a681b071a0416130712081ba71ba31b721b7a397a1973197608782a67296329661a4b49340b17691b07171206120 box30208_8_gram5_run0_eq (box30208_8_gram5_run32_eq)

def box30208_8_gram5 : Tree 12 := .close 60 0x631031bab3a7a397319661a4a96360a29361a051a641612031b750b7a697319761a460a250a2a06260327691a0416130712071ba31b73197a68732a672969286a164a063603240b17691a681b071a0416130712081ba71ba31b721b7a397a1973197608782a67296329661a4b49340b17691b07171206120
private theorem box30208_8_gram5_checked : box30208_8_gram5.checkToFrom row30208Orientation.signs (fun _ => false) box30208_8_gram4_left = true :=
  Tree.checkToFrom_close_eq box30208_8_gram5_run (by decide +kernel)

private def box30208_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_8_gram4_right.bind (run row30208Orientation.signs 32 0x721071bab7a870a8a8b7b1a780a7ba87729692868276a063b7a2ba72a0525071a051a6417120721021b750b7b2a7a1977296928675a1b0717251712071ba21b7a19782a67296928661a47693a681725171206120a697608782a6729693767693a69793767693))).map Grid.toRows)
private def box30208_8_gram6_run0 : Option (Grid 12) := box30208_8_gram6_run0Rows.map Grid.ofRows
private theorem box30208_8_gram6_run0_eq : (box30208_8_gram4_right.bind (run row30208Orientation.signs 32 0x721071bab7a870a8a8b7b1a780a7ba87729692868276a063b7a2ba72a0525071a051a6417120721021b750b7b2a7a1977296928675a1b0717251712071ba21b7a19782a67296928661a47693a681725171206120a697608782a6729693767693a69793767693)) = box30208_8_gram6_run0 := by decide +kernel

private def box30208_8_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_8_gram6_run0.bind (run row30208Orientation.signs 19 0x721071bab7a870a8a8b7b1a780a7ba87729692868276a063b7a2ba72a0525071a051a6417120))).map Grid.toRows)
private def box30208_8_gram6_run32 : Option (Grid 12) := box30208_8_gram6_run32Rows.map Grid.ofRows
private theorem box30208_8_gram6_run32_eq : (box30208_8_gram6_run0.bind (run row30208Orientation.signs 19 0x721071bab7a870a8a8b7b1a780a7ba87729692868276a063b7a2ba72a0525071a051a6417120)) = box30208_8_gram6_run32 := by decide +kernel

private theorem box30208_8_gram6_run : box30208_8_gram4_right.bind (run row30208Orientation.signs 51 0x721071bab7a870a8a8b7b1a780a7ba87729692868276a063b7a2ba72a0525071a051a6417120721021b750b7b2a7a1977296928675a1b0717251712071ba21b7a19782a67296928661a47693a681725171206120a697608782a6729693767693a69793767693) = box30208_8_gram6_run32 :=
  run_from_eq row30208Orientation.signs 32 19 0x721071bab7a870a8a8b7b1a780a7ba87729692868276a063b7a2ba72a0525071a051a6417120721021b750b7b2a7a1977296928675a1b0717251712071ba21b7a19782a67296928661a47693a681725171206120a697608782a6729693767693a69793767693 box30208_8_gram6_run0_eq (box30208_8_gram6_run32_eq)

def box30208_8_gram6 : Tree 12 := .close 51 0x721071bab7a870a8a8b7b1a780a7ba87729692868276a063b7a2ba72a0525071a051a6417120721021b750b7b2a7a1977296928675a1b0717251712071ba21b7a19782a67296928661a47693a681725171206120a697608782a6729693767693a69793767693
private theorem box30208_8_gram6_checked : box30208_8_gram6.checkToFrom row30208Orientation.signs (fun _ => false) box30208_8_gram4_right = true :=
  Tree.checkToFrom_close_eq box30208_8_gram6_run (by decide +kernel)

def box30208_8_gram4 : Tree 12 := .split 30 0x21b7a687b4876087729661a476917491a681612071ba81b7a197a6b1712021b7a1976197712072a87296928682a6a697a68760877698a697a9879386 3 9 (-74781997946546) box30208_8_gram5 box30208_8_gram6
private theorem box30208_8_gram4_checked : box30208_8_gram4.checkToFrom row30208Orientation.signs (fun _ => false) box30208_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box30208_8_gram4_run box30208_8_gram4_left_eq box30208_8_gram4_right_eq box30208_8_gram5_checked box30208_8_gram6_checked

def box30208_8_gram0 : Tree 12 := .split 38 0x82b5a1b571b5b2a5807393b1612087ba85ba71ba21ba75a885b7ba87a3876087a1b582a571a5a6837683b073807387ba75ba75a885b7a3b7ba87a1b587ba75a8b3a8a9b7a3b7ba87619487b3 8 9 (123144029708546) box30208_8_gram1 box30208_8_gram4
private theorem box30208_8_gram0_checked : box30208_8_gram0.checkToFrom row30208Orientation.signs (fun _ => false) box30208_8_start = true :=
  Tree.checkToFrom_split_eq box30208_8_gram0_run box30208_8_gram0_left_eq box30208_8_gram0_right_eq box30208_8_gram1_checked box30208_8_gram4_checked

def box30208_8 : CoherenceTree 12 := .box box30208_8_gram0

theorem box30208_8_checked : box30208_8.withAngles row30208Pattern row30208Orientation.signs row30208Cuts
    (fun _ _ => false) (206743370393976, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30208Pattern) (s := row30208Orientation.signs) (cuts := row30208Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207482242207841)) (t := box30208_8_gram0)
    box30208_8_start_eq box30208_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
