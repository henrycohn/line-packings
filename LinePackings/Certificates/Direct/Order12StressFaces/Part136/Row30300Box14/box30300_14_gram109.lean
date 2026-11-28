module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box14.Bounds

/-! # Gram checks for row 30300 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30300_14_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_14_gram1_right.bind (run row30300Orientation.signs 2 0x85b6b165))).map Grid.toRows)
private def box30300_14_gram109_run0 : Option (Grid 12) := box30300_14_gram109_run0Rows.map Grid.ofRows
private theorem box30300_14_gram109_run0_eq : (box30300_14_gram1_right.bind (run row30300Orientation.signs 2 0x85b6b165)) = box30300_14_gram109_run0 := by decide +kernel

private theorem box30300_14_gram109_run : box30300_14_gram1_right.bind (run row30300Orientation.signs 2 0x85b6b165) = box30300_14_gram109_run0 :=
  box30300_14_gram109_run0_eq

private def box30300_14_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_14_gram109_run0 0 0 4 5 (70695037946807) false).map Grid.toRows)
private def box30300_14_gram109_left : Option (Grid 12) := box30300_14_gram109_leftRows.map Grid.ofRows
private theorem box30300_14_gram109_left_eq : splitChild? row30300Orientation.signs box30300_14_gram109_run0 0 0 4 5 (70695037946807) false = box30300_14_gram109_left := by decide +kernel

private def box30300_14_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_14_gram109_run0 0 0 4 5 (70695037946807) true).map Grid.toRows)
private def box30300_14_gram109_right : Option (Grid 12) := box30300_14_gram109_rightRows.map Grid.ofRows
private theorem box30300_14_gram109_right_eq : splitChild? row30300Orientation.signs box30300_14_gram109_run0 0 0 4 5 (70695037946807) true = box30300_14_gram109_right := by decide +kernel

private def box30300_14_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_14_gram109_left.bind (run row30300Orientation.signs 2 0x95419154))).map Grid.toRows)
private def box30300_14_gram110_run0 : Option (Grid 12) := box30300_14_gram110_run0Rows.map Grid.ofRows
private theorem box30300_14_gram110_run0_eq : (box30300_14_gram109_left.bind (run row30300Orientation.signs 2 0x95419154)) = box30300_14_gram110_run0 := by decide +kernel

private theorem box30300_14_gram110_run : box30300_14_gram109_left.bind (run row30300Orientation.signs 2 0x95419154) = box30300_14_gram110_run0 :=
  box30300_14_gram110_run0_eq

def box30300_14_gram110 : Tree 12 := .close 2 0x95419154
private theorem box30300_14_gram110_checked : box30300_14_gram110.checkToFrom row30300Orientation.signs (fun _ => false) box30300_14_gram109_left = true :=
  Tree.checkToFrom_close_eq box30300_14_gram110_run (by decide +kernel)

private def box30300_14_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_14_gram109_right.bind (run row30300Orientation.signs 4 0xb194b465a6549154))).map Grid.toRows)
private def box30300_14_gram111_run0 : Option (Grid 12) := box30300_14_gram111_run0Rows.map Grid.ofRows
private theorem box30300_14_gram111_run0_eq : (box30300_14_gram109_right.bind (run row30300Orientation.signs 4 0xb194b465a6549154)) = box30300_14_gram111_run0 := by decide +kernel

private theorem box30300_14_gram111_run : box30300_14_gram109_right.bind (run row30300Orientation.signs 4 0xb194b465a6549154) = box30300_14_gram111_run0 :=
  box30300_14_gram111_run0_eq

private def box30300_14_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_14_gram111_run0 0 0 5 6 (126370530328191) false).map Grid.toRows)
private def box30300_14_gram111_left : Option (Grid 12) := box30300_14_gram111_leftRows.map Grid.ofRows
private theorem box30300_14_gram111_left_eq : splitChild? row30300Orientation.signs box30300_14_gram111_run0 0 0 5 6 (126370530328191) false = box30300_14_gram111_left := by decide +kernel

private def box30300_14_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_14_gram111_run0 0 0 5 6 (126370530328191) true).map Grid.toRows)
private def box30300_14_gram111_right : Option (Grid 12) := box30300_14_gram111_rightRows.map Grid.ofRows
private theorem box30300_14_gram111_right_eq : splitChild? row30300Orientation.signs box30300_14_gram111_run0 0 0 5 6 (126370530328191) true = box30300_14_gram111_right := by decide +kernel

private def box30300_14_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_14_gram111_left.bind (run row30300Orientation.signs 1 0x5486))).map Grid.toRows)
private def box30300_14_gram112_run0 : Option (Grid 12) := box30300_14_gram112_run0Rows.map Grid.ofRows
private theorem box30300_14_gram112_run0_eq : (box30300_14_gram111_left.bind (run row30300Orientation.signs 1 0x5486)) = box30300_14_gram112_run0 := by decide +kernel

private theorem box30300_14_gram112_run : box30300_14_gram111_left.bind (run row30300Orientation.signs 1 0x5486) = box30300_14_gram112_run0 :=
  box30300_14_gram112_run0_eq

private def box30300_14_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_14_gram112_run0 0 0 4 5 (86440907138940) false).map Grid.toRows)
private def box30300_14_gram112_left : Option (Grid 12) := box30300_14_gram112_leftRows.map Grid.ofRows
private theorem box30300_14_gram112_left_eq : splitChild? row30300Orientation.signs box30300_14_gram112_run0 0 0 4 5 (86440907138940) false = box30300_14_gram112_left := by decide +kernel

private def box30300_14_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_14_gram112_run0 0 0 4 5 (86440907138940) true).map Grid.toRows)
private def box30300_14_gram112_right : Option (Grid 12) := box30300_14_gram112_rightRows.map Grid.ofRows
private theorem box30300_14_gram112_right_eq : splitChild? row30300Orientation.signs box30300_14_gram112_run0 0 0 4 5 (86440907138940) true = box30300_14_gram112_right := by decide +kernel

private def box30300_14_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_14_gram112_left.bind (run row30300Orientation.signs 6 0x618481962194965491548154))).map Grid.toRows)
private def box30300_14_gram113_run0 : Option (Grid 12) := box30300_14_gram113_run0Rows.map Grid.ofRows
private theorem box30300_14_gram113_run0_eq : (box30300_14_gram112_left.bind (run row30300Orientation.signs 6 0x618481962194965491548154)) = box30300_14_gram113_run0 := by decide +kernel

private theorem box30300_14_gram113_run : box30300_14_gram112_left.bind (run row30300Orientation.signs 6 0x618481962194965491548154) = box30300_14_gram113_run0 :=
  box30300_14_gram113_run0_eq

private def box30300_14_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_14_gram113_run0 0 0 5 6 (116699857056790) false).map Grid.toRows)
private def box30300_14_gram113_left : Option (Grid 12) := box30300_14_gram113_leftRows.map Grid.ofRows
private theorem box30300_14_gram113_left_eq : splitChild? row30300Orientation.signs box30300_14_gram113_run0 0 0 5 6 (116699857056790) false = box30300_14_gram113_left := by decide +kernel

private def box30300_14_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_14_gram113_run0 0 0 5 6 (116699857056790) true).map Grid.toRows)
private def box30300_14_gram113_right : Option (Grid 12) := box30300_14_gram113_rightRows.map Grid.ofRows
private theorem box30300_14_gram113_right_eq : splitChild? row30300Orientation.signs box30300_14_gram113_run0 0 0 5 6 (116699857056790) true = box30300_14_gram113_right := by decide +kernel

private theorem box30300_14_gram114_run : box30300_14_gram113_left.bind (run row30300Orientation.signs 0 0x0) = box30300_14_gram113_left :=
  run_from_zero row30300Orientation.signs 0 box30300_14_gram113_left

private def box30300_14_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_14_gram113_left 0 0 4 5 (78567972542873) false).map Grid.toRows)
private def box30300_14_gram114_left : Option (Grid 12) := box30300_14_gram114_leftRows.map Grid.ofRows
private theorem box30300_14_gram114_left_eq : splitChild? row30300Orientation.signs box30300_14_gram113_left 0 0 4 5 (78567972542873) false = box30300_14_gram114_left := by decide +kernel

private def box30300_14_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_14_gram113_left 0 0 4 5 (78567972542873) true).map Grid.toRows)
private def box30300_14_gram114_right : Option (Grid 12) := box30300_14_gram114_rightRows.map Grid.ofRows
private theorem box30300_14_gram114_right_eq : splitChild? row30300Orientation.signs box30300_14_gram113_left 0 0 4 5 (78567972542873) true = box30300_14_gram114_right := by decide +kernel

private def box30300_14_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_14_gram114_left.bind (run row30300Orientation.signs 22 0x53a8a36553a8a36153615360316053986052a6b1936150613160a25461546052506193b86194856496549154))).map Grid.toRows)
private def box30300_14_gram115_run0 : Option (Grid 12) := box30300_14_gram115_run0Rows.map Grid.ofRows
private theorem box30300_14_gram115_run0_eq : (box30300_14_gram114_left.bind (run row30300Orientation.signs 22 0x53a8a36553a8a36153615360316053986052a6b1936150613160a25461546052506193b86194856496549154)) = box30300_14_gram115_run0 := by decide +kernel

private theorem box30300_14_gram115_run : box30300_14_gram114_left.bind (run row30300Orientation.signs 22 0x53a8a36553a8a36153615360316053986052a6b1936150613160a25461546052506193b86194856496549154) = box30300_14_gram115_run0 :=
  box30300_14_gram115_run0_eq

private def box30300_14_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_14_gram115_run0 0 0 5 6 (111864520421089) false).map Grid.toRows)
private def box30300_14_gram115_left : Option (Grid 12) := box30300_14_gram115_leftRows.map Grid.ofRows
private theorem box30300_14_gram115_left_eq : splitChild? row30300Orientation.signs box30300_14_gram115_run0 0 0 5 6 (111864520421089) false = box30300_14_gram115_left := by decide +kernel

private def box30300_14_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_14_gram115_run0 0 0 5 6 (111864520421089) true).map Grid.toRows)
private def box30300_14_gram115_right : Option (Grid 12) := box30300_14_gram115_rightRows.map Grid.ofRows
private theorem box30300_14_gram115_right_eq : splitChild? row30300Orientation.signs box30300_14_gram115_run0 0 0 5 6 (111864520421089) true = box30300_14_gram115_right := by decide +kernel

private def box30300_14_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_14_gram115_left.bind (run row30300Orientation.signs 32 0x96434382639143919361963182909230312032106398329893b7b3a73195a36597a38093ba7390635362936131203210b398639893b7b3a73195b385a365326553629732936190513160321063a872a893b7b3a7b385a3653265316587a3536260529732ba61a361936150613160321063a853a872a832a872b697b5a1959385a365a2653165a9546052b5615361506192515021316087b953a8b896a986b286a685a365826521659864856496546154605253615061))).map Grid.toRows)
private def box30300_14_gram116_run0 : Option (Grid 12) := box30300_14_gram116_run0Rows.map Grid.ofRows
private theorem box30300_14_gram116_run0_eq : (box30300_14_gram115_left.bind (run row30300Orientation.signs 32 0x96434382639143919361963182909230312032106398329893b7b3a73195a36597a38093ba7390635362936131203210b398639893b7b3a73195b385a365326553629732936190513160321063a872a893b7b3a7b385a3653265316587a3536260529732ba61a361936150613160321063a853a872a832a872b697b5a1959385a365a2653165a9546052b5615361506192515021316087b953a8b896a986b286a685a365826521659864856496546154605253615061)) = box30300_14_gram116_run0 := by decide +kernel

private def box30300_14_gram116_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_14_gram116_run0.bind (run row30300Orientation.signs 32 0x96434382639143919361963182909230312032106398329893b7b3a73195a36597a38093ba7390635362936131203210b398639893b7b3a73195b385a365326553629732936190513160321063a872a893b7b3a7b385a3653265316587a3536260529732ba61a361936150613160321063a853a872a8))).map Grid.toRows)
private def box30300_14_gram116_run32 : Option (Grid 12) := box30300_14_gram116_run32Rows.map Grid.ofRows
private theorem box30300_14_gram116_run32_eq : (box30300_14_gram116_run0.bind (run row30300Orientation.signs 32 0x96434382639143919361963182909230312032106398329893b7b3a73195a36597a38093ba7390635362936131203210b398639893b7b3a73195b385a365326553629732936190513160321063a872a893b7b3a7b385a3653265316587a3536260529732ba61a361936150613160321063a853a872a8)) = box30300_14_gram116_run32 := by decide +kernel

private def box30300_14_gram116_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_14_gram116_run32.bind (run row30300Orientation.signs 27 0x96434382639143919361963182909230312032106398329893b7b3a73195a36597a38093ba7390635362936131203210b398639893b7))).map Grid.toRows)
private def box30300_14_gram116_run64 : Option (Grid 12) := box30300_14_gram116_run64Rows.map Grid.ofRows
private theorem box30300_14_gram116_run64_eq : (box30300_14_gram116_run32.bind (run row30300Orientation.signs 27 0x96434382639143919361963182909230312032106398329893b7b3a73195a36597a38093ba7390635362936131203210b398639893b7)) = box30300_14_gram116_run64 := by decide +kernel

private theorem box30300_14_gram116_run : box30300_14_gram115_left.bind (run row30300Orientation.signs 91 0x96434382639143919361963182909230312032106398329893b7b3a73195a36597a38093ba7390635362936131203210b398639893b7b3a73195b385a365326553629732936190513160321063a872a893b7b3a7b385a3653265316587a3536260529732ba61a361936150613160321063a853a872a832a872b697b5a1959385a365a2653165a9546052b5615361506192515021316087b953a8b896a986b286a685a365826521659864856496546154605253615061) = box30300_14_gram116_run64 :=
  run_from_eq row30300Orientation.signs 32 59 0x96434382639143919361963182909230312032106398329893b7b3a73195a36597a38093ba7390635362936131203210b398639893b7b3a73195b385a365326553629732936190513160321063a872a893b7b3a7b385a3653265316587a3536260529732ba61a361936150613160321063a853a872a832a872b697b5a1959385a365a2653165a9546052b5615361506192515021316087b953a8b896a986b286a685a365826521659864856496546154605253615061 box30300_14_gram116_run0_eq (run_from_eq row30300Orientation.signs 32 27 0x96434382639143919361963182909230312032106398329893b7b3a73195a36597a38093ba7390635362936131203210b398639893b7b3a73195b385a365326553629732936190513160321063a872a893b7b3a7b385a3653265316587a3536260529732ba61a361936150613160321063a853a872a8 box30300_14_gram116_run32_eq (box30300_14_gram116_run64_eq))

def box30300_14_gram116 : Tree 12 := .close 91 0x96434382639143919361963182909230312032106398329893b7b3a73195a36597a38093ba7390635362936131203210b398639893b7b3a73195b385a365326553629732936190513160321063a872a893b7b3a7b385a3653265316587a3536260529732ba61a361936150613160321063a853a872a832a872b697b5a1959385a365a2653165a9546052b5615361506192515021316087b953a8b896a986b286a685a365826521659864856496546154605253615061
private theorem box30300_14_gram116_checked : box30300_14_gram116.checkToFrom row30300Orientation.signs (fun _ => false) box30300_14_gram115_left = true :=
  Tree.checkToFrom_close_eq box30300_14_gram116_run (by decide +kernel)

private def box30300_14_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_14_gram115_right.bind (run row30300Orientation.signs 26 0x6052506163a87465a3656052b56153615061316087b953a8b896a986a6854265b165216598648564a65496546154706360525061))).map Grid.toRows)
private def box30300_14_gram117_run0 : Option (Grid 12) := box30300_14_gram117_run0Rows.map Grid.ofRows
private theorem box30300_14_gram117_run0_eq : (box30300_14_gram115_right.bind (run row30300Orientation.signs 26 0x6052506163a87465a3656052b56153615061316087b953a8b896a986a6854265b165216598648564a65496546154706360525061)) = box30300_14_gram117_run0 := by decide +kernel

private theorem box30300_14_gram117_run : box30300_14_gram115_right.bind (run row30300Orientation.signs 26 0x6052506163a87465a3656052b56153615061316087b953a8b896a986a6854265b165216598648564a65496546154706360525061) = box30300_14_gram117_run0 :=
  box30300_14_gram117_run0_eq

private def box30300_14_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_14_gram117_run0 0 0 4 5 (74631505244840) false).map Grid.toRows)
private def box30300_14_gram117_left : Option (Grid 12) := box30300_14_gram117_leftRows.map Grid.ofRows
private theorem box30300_14_gram117_left_eq : splitChild? row30300Orientation.signs box30300_14_gram117_run0 0 0 4 5 (74631505244840) false = box30300_14_gram117_left := by decide +kernel

private def box30300_14_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_14_gram117_run0 0 0 4 5 (74631505244840) true).map Grid.toRows)
private def box30300_14_gram117_right : Option (Grid 12) := box30300_14_gram117_rightRows.map Grid.ofRows
private theorem box30300_14_gram117_right_eq : splitChild? row30300Orientation.signs box30300_14_gram117_run0 0 0 4 5 (74631505244840) true = box30300_14_gram117_right := by decide +kernel

private def box30300_14_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_14_gram117_left.bind (run row30300Orientation.signs 32 0x93b7b3a7ba85b385a365856497a397325491ba61b561a3619361536192513290316063a853a872a832a893b7b3a772b6b28697b5a195ba85a985a685b385a285a3658265216575a498648564a954965492549154615460525361506190513160))).map Grid.toRows)
private def box30300_14_gram118_run0 : Option (Grid 12) := box30300_14_gram118_run0Rows.map Grid.ofRows
private theorem box30300_14_gram118_run0_eq : (box30300_14_gram117_left.bind (run row30300Orientation.signs 32 0x93b7b3a7ba85b385a365856497a397325491ba61b561a3619361536192513290316063a853a872a832a893b7b3a772b6b28697b5a195ba85a985a685b385a285a3658265216575a498648564a954965492549154615460525361506190513160)) = box30300_14_gram118_run0 := by decide +kernel

private def box30300_14_gram118_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_14_gram118_run0.bind (run row30300Orientation.signs 16 0x93b7b3a7ba85b385a365856497a397325491ba61b561a3619361536192513290))).map Grid.toRows)
private def box30300_14_gram118_run32 : Option (Grid 12) := box30300_14_gram118_run32Rows.map Grid.ofRows
private theorem box30300_14_gram118_run32_eq : (box30300_14_gram118_run0.bind (run row30300Orientation.signs 16 0x93b7b3a7ba85b385a365856497a397325491ba61b561a3619361536192513290)) = box30300_14_gram118_run32 := by decide +kernel

private theorem box30300_14_gram118_run : box30300_14_gram117_left.bind (run row30300Orientation.signs 48 0x93b7b3a7ba85b385a365856497a397325491ba61b561a3619361536192513290316063a853a872a832a893b7b3a772b6b28697b5a195ba85a985a685b385a285a3658265216575a498648564a954965492549154615460525361506190513160) = box30300_14_gram118_run32 :=
  run_from_eq row30300Orientation.signs 32 16 0x93b7b3a7ba85b385a365856497a397325491ba61b561a3619361536192513290316063a853a872a832a893b7b3a772b6b28697b5a195ba85a985a685b385a285a3658265216575a498648564a954965492549154615460525361506190513160 box30300_14_gram118_run0_eq (box30300_14_gram118_run32_eq)

def box30300_14_gram118 : Tree 12 := .close 48 0x93b7b3a7ba85b385a365856497a397325491ba61b561a3619361536192513290316063a853a872a832a893b7b3a772b6b28697b5a195ba85a985a685b385a285a3658265216575a498648564a954965492549154615460525361506190513160
private theorem box30300_14_gram118_checked : box30300_14_gram118.checkToFrom row30300Orientation.signs (fun _ => false) box30300_14_gram117_left = true :=
  Tree.checkToFrom_close_eq box30300_14_gram118_run (by decide +kernel)

private def box30300_14_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_14_gram117_right.bind (run row30300Orientation.signs 32 0x32103298319893b7b3a7b385a36581549763973276a1ba619361536132903160712063a853a872a893b782b672b6b8967096b28697b5a195a985a685b385b365a365b2658265216575a49864b5648564a954a6549654a25492546154605276a153615061905131607120))).map Grid.toRows)
private def box30300_14_gram119_run0 : Option (Grid 12) := box30300_14_gram119_run0Rows.map Grid.ofRows
private theorem box30300_14_gram119_run0_eq : (box30300_14_gram117_right.bind (run row30300Orientation.signs 32 0x32103298319893b7b3a7b385a36581549763973276a1ba619361536132903160712063a853a872a893b782b672b6b8967096b28697b5a195a985a685b385b365a365b2658265216575a49864b5648564a954a6549654a25492546154605276a153615061905131607120)) = box30300_14_gram119_run0 := by decide +kernel

private def box30300_14_gram119_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_14_gram119_run0.bind (run row30300Orientation.signs 21 0x32103298319893b7b3a7b385a36581549763973276a1ba619361536132903160712063a853a872a893b7))).map Grid.toRows)
private def box30300_14_gram119_run32 : Option (Grid 12) := box30300_14_gram119_run32Rows.map Grid.ofRows
private theorem box30300_14_gram119_run32_eq : (box30300_14_gram119_run0.bind (run row30300Orientation.signs 21 0x32103298319893b7b3a7b385a36581549763973276a1ba619361536132903160712063a853a872a893b7)) = box30300_14_gram119_run32 := by decide +kernel

private theorem box30300_14_gram119_run : box30300_14_gram117_right.bind (run row30300Orientation.signs 53 0x32103298319893b7b3a7b385a36581549763973276a1ba619361536132903160712063a853a872a893b782b672b6b8967096b28697b5a195a985a685b385b365a365b2658265216575a49864b5648564a954a6549654a25492546154605276a153615061905131607120) = box30300_14_gram119_run32 :=
  run_from_eq row30300Orientation.signs 32 21 0x32103298319893b7b3a7b385a36581549763973276a1ba619361536132903160712063a853a872a893b782b672b6b8967096b28697b5a195a985a685b385b365a365b2658265216575a49864b5648564a954a6549654a25492546154605276a153615061905131607120 box30300_14_gram119_run0_eq (box30300_14_gram119_run32_eq)

def box30300_14_gram119 : Tree 12 := .close 53 0x32103298319893b7b3a7b385a36581549763973276a1ba619361536132903160712063a853a872a893b782b672b6b8967096b28697b5a195a985a685b385b365a365b2658265216575a49864b5648564a954a6549654a25492546154605276a153615061905131607120
private theorem box30300_14_gram119_checked : box30300_14_gram119.checkToFrom row30300Orientation.signs (fun _ => false) box30300_14_gram117_right = true :=
  Tree.checkToFrom_close_eq box30300_14_gram119_run (by decide +kernel)

def box30300_14_gram117 : Tree 12 := .split 26 0x6052506163a87465a3656052b56153615061316087b953a8b896a986a6854265b165216598648564a65496546154706360525061 4 5 (74631505244840) box30300_14_gram118 box30300_14_gram119
private theorem box30300_14_gram117_checked : box30300_14_gram117.checkToFrom row30300Orientation.signs (fun _ => false) box30300_14_gram115_right = true :=
  Tree.checkToFrom_split_eq box30300_14_gram117_run box30300_14_gram117_left_eq box30300_14_gram117_right_eq box30300_14_gram118_checked box30300_14_gram119_checked

def box30300_14_gram115 : Tree 12 := .split 22 0x53a8a36553a8a36153615360316053986052a6b1936150613160a25461546052506193b86194856496549154 5 6 (111864520421089) box30300_14_gram116 box30300_14_gram117
private theorem box30300_14_gram115_checked : box30300_14_gram115.checkToFrom row30300Orientation.signs (fun _ => false) box30300_14_gram114_left = true :=
  Tree.checkToFrom_split_eq box30300_14_gram115_run box30300_14_gram115_left_eq box30300_14_gram115_right_eq box30300_14_gram116_checked box30300_14_gram117_checked

private def box30300_14_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_14_gram114_right.bind (run row30300Orientation.signs 27 0x53605398a1959864a954936150613160a6b863a8a9b5b5946184b864815460525061a6b893b6a376b865b4657465b5648564a6549654))).map Grid.toRows)
private def box30300_14_gram120_run0 : Option (Grid 12) := box30300_14_gram120_run0Rows.map Grid.ofRows
private theorem box30300_14_gram120_run0_eq : (box30300_14_gram114_right.bind (run row30300Orientation.signs 27 0x53605398a1959864a954936150613160a6b863a8a9b5b5946184b864815460525061a6b893b6a376b865b4657465b5648564a6549654)) = box30300_14_gram120_run0 := by decide +kernel

private theorem box30300_14_gram120_run : box30300_14_gram114_right.bind (run row30300Orientation.signs 27 0x53605398a1959864a954936150613160a6b863a8a9b5b5946184b864815460525061a6b893b6a376b865b4657465b5648564a6549654) = box30300_14_gram120_run0 :=
  box30300_14_gram120_run0_eq

private def box30300_14_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_14_gram120_run0 0 0 5 6 (111864520421089) false).map Grid.toRows)
private def box30300_14_gram120_left : Option (Grid 12) := box30300_14_gram120_leftRows.map Grid.ofRows
private theorem box30300_14_gram120_left_eq : splitChild? row30300Orientation.signs box30300_14_gram120_run0 0 0 5 6 (111864520421089) false = box30300_14_gram120_left := by decide +kernel

private def box30300_14_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_14_gram120_run0 0 0 5 6 (111864520421089) true).map Grid.toRows)
private def box30300_14_gram120_right : Option (Grid 12) := box30300_14_gram120_rightRows.map Grid.ofRows
private theorem box30300_14_gram120_right_eq : splitChild? row30300Orientation.signs box30300_14_gram120_run0 0 0 5 6 (111864520421089) true = box30300_14_gram120_right := by decide +kernel

private def box30300_14_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_14_gram120_left.bind (run row30300Orientation.signs 20 0xa361536190513160746575a46052506175ba63a86052ba61a3615021316063a853a821656154a361))).map Grid.toRows)
private def box30300_14_gram121_run0 : Option (Grid 12) := box30300_14_gram121_run0Rows.map Grid.ofRows
private theorem box30300_14_gram121_run0_eq : (box30300_14_gram120_left.bind (run row30300Orientation.signs 20 0xa361536190513160746575a46052506175ba63a86052ba61a3615021316063a853a821656154a361)) = box30300_14_gram121_run0 := by decide +kernel

private theorem box30300_14_gram121_run : box30300_14_gram120_left.bind (run row30300Orientation.signs 20 0xa361536190513160746575a46052506175ba63a86052ba61a3615021316063a853a821656154a361) = box30300_14_gram121_run0 :=
  box30300_14_gram121_run0_eq

private def box30300_14_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_14_gram121_run0 0 0 4 5 (82504439840906) false).map Grid.toRows)
private def box30300_14_gram121_left : Option (Grid 12) := box30300_14_gram121_leftRows.map Grid.ofRows
private theorem box30300_14_gram121_left_eq : splitChild? row30300Orientation.signs box30300_14_gram121_run0 0 0 4 5 (82504439840906) false = box30300_14_gram121_left := by decide +kernel

private def box30300_14_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_14_gram121_run0 0 0 4 5 (82504439840906) true).map Grid.toRows)
private def box30300_14_gram121_right : Option (Grid 12) := box30300_14_gram121_rightRows.map Grid.ofRows
private theorem box30300_14_gram121_right_eq : splitChild? row30300Orientation.signs box30300_14_gram121_run0 0 0 4 5 (82504439840906) true = box30300_14_gram121_right := by decide +kernel

private def box30300_14_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_14_gram121_left.bind (run row30300Orientation.signs 32 0x71b6719676939763716376b1936171307120312063a83298319893b7b3a772b6b296709697b5b385a36575a4925481547083605276a1536190515021316075ba87b963a853a88096b28697b571a5a195a985a685a485746582654265216575a4b594b19498648564a954965491546154))).map Grid.toRows)
private def box30300_14_gram122_run0 : Option (Grid 12) := box30300_14_gram122_run0Rows.map Grid.ofRows
private theorem box30300_14_gram122_run0_eq : (box30300_14_gram121_left.bind (run row30300Orientation.signs 32 0x71b6719676939763716376b1936171307120312063a83298319893b7b3a772b6b296709697b5b385a36575a4925481547083605276a1536190515021316075ba87b963a853a88096b28697b571a5a195a985a685a485746582654265216575a4b594b19498648564a954965491546154)) = box30300_14_gram122_run0 := by decide +kernel

private def box30300_14_gram122_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_14_gram122_run0.bind (run row30300Orientation.signs 24 0x71b6719676939763716376b1936171307120312063a83298319893b7b3a772b6b296709697b5b385a36575a492548154))).map Grid.toRows)
private def box30300_14_gram122_run32 : Option (Grid 12) := box30300_14_gram122_run32Rows.map Grid.ofRows
private theorem box30300_14_gram122_run32_eq : (box30300_14_gram122_run0.bind (run row30300Orientation.signs 24 0x71b6719676939763716376b1936171307120312063a83298319893b7b3a772b6b296709697b5b385a36575a492548154)) = box30300_14_gram122_run32 := by decide +kernel

private theorem box30300_14_gram122_run : box30300_14_gram121_left.bind (run row30300Orientation.signs 56 0x71b6719676939763716376b1936171307120312063a83298319893b7b3a772b6b296709697b5b385a36575a4925481547083605276a1536190515021316075ba87b963a853a88096b28697b571a5a195a985a685a485746582654265216575a4b594b19498648564a954965491546154) = box30300_14_gram122_run32 :=
  run_from_eq row30300Orientation.signs 32 24 0x71b6719676939763716376b1936171307120312063a83298319893b7b3a772b6b296709697b5b385a36575a4925481547083605276a1536190515021316075ba87b963a853a88096b28697b571a5a195a985a685a485746582654265216575a4b594b19498648564a954965491546154 box30300_14_gram122_run0_eq (box30300_14_gram122_run32_eq)

def box30300_14_gram122 : Tree 12 := .close 56 0x71b6719676939763716376b1936171307120312063a83298319893b7b3a772b6b296709697b5b385a36575a4925481547083605276a1536190515021316075ba87b963a853a88096b28697b571a5a195a985a685a485746582654265216575a4b594b19498648564a954965491546154
private theorem box30300_14_gram122_checked : box30300_14_gram122.checkToFrom row30300Orientation.signs (fun _ => false) box30300_14_gram121_left = true :=
  Tree.checkToFrom_close_eq box30300_14_gram122_run (by decide +kernel)

private def box30300_14_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_14_gram121_right.bind (run row30300Orientation.signs 32 0x92312130312032103298319893b7b385b594b86492548154976376a193615361316063a853a893b797b571a5a195b385b865b465826542659864b5648564a954a654965491546154))).map Grid.toRows)
private def box30300_14_gram123_run0 : Option (Grid 12) := box30300_14_gram123_run0Rows.map Grid.ofRows
private theorem box30300_14_gram123_run0_eq : (box30300_14_gram121_right.bind (run row30300Orientation.signs 32 0x92312130312032103298319893b7b385b594b86492548154976376a193615361316063a853a893b797b571a5a195b385b865b465826542659864b5648564a954a654965491546154)) = box30300_14_gram123_run0 := by decide +kernel

private def box30300_14_gram123_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_14_gram123_run0.bind (run row30300Orientation.signs 4 0x9231213031203210))).map Grid.toRows)
private def box30300_14_gram123_run32 : Option (Grid 12) := box30300_14_gram123_run32Rows.map Grid.ofRows
private theorem box30300_14_gram123_run32_eq : (box30300_14_gram123_run0.bind (run row30300Orientation.signs 4 0x9231213031203210)) = box30300_14_gram123_run32 := by decide +kernel

private theorem box30300_14_gram123_run : box30300_14_gram121_right.bind (run row30300Orientation.signs 36 0x92312130312032103298319893b7b385b594b86492548154976376a193615361316063a853a893b797b571a5a195b385b865b465826542659864b5648564a954a654965491546154) = box30300_14_gram123_run32 :=
  run_from_eq row30300Orientation.signs 32 4 0x92312130312032103298319893b7b385b594b86492548154976376a193615361316063a853a893b797b571a5a195b385b865b465826542659864b5648564a954a654965491546154 box30300_14_gram123_run0_eq (box30300_14_gram123_run32_eq)

def box30300_14_gram123 : Tree 12 := .close 36 0x92312130312032103298319893b7b385b594b86492548154976376a193615361316063a853a893b797b571a5a195b385b865b465826542659864b5648564a954a654965491546154
private theorem box30300_14_gram123_checked : box30300_14_gram123.checkToFrom row30300Orientation.signs (fun _ => false) box30300_14_gram121_right = true :=
  Tree.checkToFrom_close_eq box30300_14_gram123_run (by decide +kernel)

def box30300_14_gram121 : Tree 12 := .split 20 0xa361536190513160746575a46052506175ba63a86052ba61a3615021316063a853a821656154a361 4 5 (82504439840906) box30300_14_gram122 box30300_14_gram123
private theorem box30300_14_gram121_checked : box30300_14_gram121.checkToFrom row30300Orientation.signs (fun _ => false) box30300_14_gram120_left = true :=
  Tree.checkToFrom_split_eq box30300_14_gram121_run box30300_14_gram121_left_eq box30300_14_gram121_right_eq box30300_14_gram122_checked box30300_14_gram123_checked

private def box30300_14_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_14_gram120_right.bind (run row30300Orientation.signs 32 0x9631312063a83298319893b797b531b5a685b385a3658265216575a46184b8649854925481545361316075b963a853a885b642b6b586b286a6b5b4657465b265826575a4b5648564a65496546052a3615061))).map Grid.toRows)
private def box30300_14_gram124_run0 : Option (Grid 12) := box30300_14_gram124_run0Rows.map Grid.ofRows
private theorem box30300_14_gram124_run0_eq : (box30300_14_gram120_right.bind (run row30300Orientation.signs 32 0x9631312063a83298319893b797b531b5a685b385a3658265216575a46184b8649854925481545361316075b963a853a885b642b6b586b286a6b5b4657465b265826575a4b5648564a65496546052a3615061)) = box30300_14_gram124_run0 := by decide +kernel

private def box30300_14_gram124_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_14_gram124_run0.bind (run row30300Orientation.signs 9 0x9631312063a83298319893b797b531b5a685))).map Grid.toRows)
private def box30300_14_gram124_run32 : Option (Grid 12) := box30300_14_gram124_run32Rows.map Grid.ofRows
private theorem box30300_14_gram124_run32_eq : (box30300_14_gram124_run0.bind (run row30300Orientation.signs 9 0x9631312063a83298319893b797b531b5a685)) = box30300_14_gram124_run32 := by decide +kernel

private theorem box30300_14_gram124_run : box30300_14_gram120_right.bind (run row30300Orientation.signs 41 0x9631312063a83298319893b797b531b5a685b385a3658265216575a46184b8649854925481545361316075b963a853a885b642b6b586b286a6b5b4657465b265826575a4b5648564a65496546052a3615061) = box30300_14_gram124_run32 :=
  run_from_eq row30300Orientation.signs 32 9 0x9631312063a83298319893b797b531b5a685b385a3658265216575a46184b8649854925481545361316075b963a853a885b642b6b586b286a6b5b4657465b265826575a4b5648564a65496546052a3615061 box30300_14_gram124_run0_eq (box30300_14_gram124_run32_eq)

def box30300_14_gram124 : Tree 12 := .close 41 0x9631312063a83298319893b797b531b5a685b385a3658265216575a46184b8649854925481545361316075b963a853a885b642b6b586b286a6b5b4657465b265826575a4b5648564a65496546052a3615061
private theorem box30300_14_gram124_checked : box30300_14_gram124.checkToFrom row30300Orientation.signs (fun _ => false) box30300_14_gram120_right = true :=
  Tree.checkToFrom_close_eq box30300_14_gram124_run (by decide +kernel)

def box30300_14_gram120 : Tree 12 := .split 27 0x53605398a1959864a954936150613160a6b863a8a9b5b5946184b864815460525061a6b893b6a376b865b4657465b5648564a6549654 5 6 (111864520421089) box30300_14_gram121 box30300_14_gram124
private theorem box30300_14_gram120_checked : box30300_14_gram120.checkToFrom row30300Orientation.signs (fun _ => false) box30300_14_gram114_right = true :=
  Tree.checkToFrom_split_eq box30300_14_gram120_run box30300_14_gram120_left_eq box30300_14_gram120_right_eq box30300_14_gram121_checked box30300_14_gram124_checked

def box30300_14_gram114 : Tree 12 := .split 0 0x0 4 5 (78567972542873) box30300_14_gram115 box30300_14_gram120
private theorem box30300_14_gram114_checked : box30300_14_gram114.checkToFrom row30300Orientation.signs (fun _ => false) box30300_14_gram113_left = true :=
  Tree.checkToFrom_split_eq box30300_14_gram114_run box30300_14_gram114_left_eq box30300_14_gram114_right_eq box30300_14_gram115_checked box30300_14_gram120_checked

private def box30300_14_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_14_gram113_right.bind (run row30300Orientation.signs 32 0xb18771b6719687937693976371638753536276b19361329071603160713075ba63a853a893b73196709697b561b5a685b36571b475a498648564ba549654925491548154708390636052b561b361a361936190615061316075ba87b974b996b863a853a893b78096ba86b586548697b574b561b576a5a685b36575a4b194b864b361a36190619051316075baa6b893b863a853a885b642b6b586b286a376a6b574b561b5b865b465b2658265b165ba6498648564a65496546052b5615061))).map Grid.toRows)
private def box30300_14_gram125_run0 : Option (Grid 12) := box30300_14_gram125_run0Rows.map Grid.ofRows
private theorem box30300_14_gram125_run0_eq : (box30300_14_gram113_right.bind (run row30300Orientation.signs 32 0xb18771b6719687937693976371638753536276b19361329071603160713075ba63a853a893b73196709697b561b5a685b36571b475a498648564ba549654925491548154708390636052b561b361a361936190615061316075ba87b974b996b863a853a893b78096ba86b586548697b574b561b576a5a685b36575a4b194b864b361a36190619051316075baa6b893b863a853a885b642b6b586b286a376a6b574b561b5b865b465b2658265b165ba6498648564a65496546052b5615061)) = box30300_14_gram125_run0 := by decide +kernel

private def box30300_14_gram125_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_14_gram125_run0.bind (run row30300Orientation.signs 32 0xb18771b6719687937693976371638753536276b19361329071603160713075ba63a853a893b73196709697b561b5a685b36571b475a498648564ba549654925491548154708390636052b561b361a361936190615061316075ba87b974b996b863a853a893b78096ba86b586548697b574b561b576a5a685b36575a4b194))).map Grid.toRows)
private def box30300_14_gram125_run32 : Option (Grid 12) := box30300_14_gram125_run32Rows.map Grid.ofRows
private theorem box30300_14_gram125_run32_eq : (box30300_14_gram125_run0.bind (run row30300Orientation.signs 32 0xb18771b6719687937693976371638753536276b19361329071603160713075ba63a853a893b73196709697b561b5a685b36571b475a498648564ba549654925491548154708390636052b561b361a361936190615061316075ba87b974b996b863a853a893b78096ba86b586548697b574b561b576a5a685b36575a4b194)) = box30300_14_gram125_run32 := by decide +kernel

private def box30300_14_gram125_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_14_gram125_run32.bind (run row30300Orientation.signs 31 0xb18771b6719687937693976371638753536276b19361329071603160713075ba63a853a893b73196709697b561b5a685b36571b475a498648564ba549654))).map Grid.toRows)
private def box30300_14_gram125_run64 : Option (Grid 12) := box30300_14_gram125_run64Rows.map Grid.ofRows
private theorem box30300_14_gram125_run64_eq : (box30300_14_gram125_run32.bind (run row30300Orientation.signs 31 0xb18771b6719687937693976371638753536276b19361329071603160713075ba63a853a893b73196709697b561b5a685b36571b475a498648564ba549654)) = box30300_14_gram125_run64 := by decide +kernel

private theorem box30300_14_gram125_run : box30300_14_gram113_right.bind (run row30300Orientation.signs 95 0xb18771b6719687937693976371638753536276b19361329071603160713075ba63a853a893b73196709697b561b5a685b36571b475a498648564ba549654925491548154708390636052b561b361a361936190615061316075ba87b974b996b863a853a893b78096ba86b586548697b574b561b576a5a685b36575a4b194b864b361a36190619051316075baa6b893b863a853a885b642b6b586b286a376a6b574b561b5b865b465b2658265b165ba6498648564a65496546052b5615061) = box30300_14_gram125_run64 :=
  run_from_eq row30300Orientation.signs 32 63 0xb18771b6719687937693976371638753536276b19361329071603160713075ba63a853a893b73196709697b561b5a685b36571b475a498648564ba549654925491548154708390636052b561b361a361936190615061316075ba87b974b996b863a853a893b78096ba86b586548697b574b561b576a5a685b36575a4b194b864b361a36190619051316075baa6b893b863a853a885b642b6b586b286a376a6b574b561b5b865b465b2658265b165ba6498648564a65496546052b5615061 box30300_14_gram125_run0_eq (run_from_eq row30300Orientation.signs 32 31 0xb18771b6719687937693976371638753536276b19361329071603160713075ba63a853a893b73196709697b561b5a685b36571b475a498648564ba549654925491548154708390636052b561b361a361936190615061316075ba87b974b996b863a853a893b78096ba86b586548697b574b561b576a5a685b36575a4b194 box30300_14_gram125_run32_eq (box30300_14_gram125_run64_eq))

def box30300_14_gram125 : Tree 12 := .close 95 0xb18771b6719687937693976371638753536276b19361329071603160713075ba63a853a893b73196709697b561b5a685b36571b475a498648564ba549654925491548154708390636052b561b361a361936190615061316075ba87b974b996b863a853a893b78096ba86b586548697b574b561b576a5a685b36575a4b194b864b361a36190619051316075baa6b893b863a853a885b642b6b586b286a376a6b574b561b5b865b465b2658265b165ba6498648564a65496546052b5615061
private theorem box30300_14_gram125_checked : box30300_14_gram125.checkToFrom row30300Orientation.signs (fun _ => false) box30300_14_gram113_right = true :=
  Tree.checkToFrom_close_eq box30300_14_gram125_run (by decide +kernel)

def box30300_14_gram113 : Tree 12 := .split 6 0x618481962194965491548154 5 6 (116699857056790) box30300_14_gram114 box30300_14_gram125
private theorem box30300_14_gram113_checked : box30300_14_gram113.checkToFrom row30300Orientation.signs (fun _ => false) box30300_14_gram112_left = true :=
  Tree.checkToFrom_split_eq box30300_14_gram113_run box30300_14_gram113_left_eq box30300_14_gram113_right_eq box30300_14_gram114_checked box30300_14_gram125_checked

private def box30300_14_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_14_gram112_right.bind (run row30300Orientation.signs 32 0x653232105398329893b731b721b67196b376b385b28561849864856496549154815497637163536276a193613290316063a893b78196719697b5a1b5b2a5b385a265826571b475a476a1b361936190619051316075ba71ba74b9a6b896b863a853a8ba86548697b5a1b5746571b475a4b1946184b86498646052506174b9a6b896b893b88196ba86b586a37697b561b5b865b4657465b194b5648564a6549654a25491548154))).map Grid.toRows)
private def box30300_14_gram126_run0 : Option (Grid 12) := box30300_14_gram126_run0Rows.map Grid.ofRows
private theorem box30300_14_gram126_run0_eq : (box30300_14_gram112_right.bind (run row30300Orientation.signs 32 0x653232105398329893b731b721b67196b376b385b28561849864856496549154815497637163536276a193613290316063a893b78196719697b5a1b5b2a5b385a265826571b475a476a1b361936190619051316075ba71ba74b9a6b896b863a853a8ba86548697b5a1b5746571b475a4b1946184b86498646052506174b9a6b896b893b88196ba86b586a37697b561b5b865b4657465b194b5648564a6549654a25491548154)) = box30300_14_gram126_run0 := by decide +kernel

private def box30300_14_gram126_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_14_gram126_run0.bind (run row30300Orientation.signs 32 0x653232105398329893b731b721b67196b376b385b28561849864856496549154815497637163536276a193613290316063a893b78196719697b5a1b5b2a5b385a265826571b475a476a1b361936190619051316075ba71ba74b9a6b896b863a853a8ba865486))).map Grid.toRows)
private def box30300_14_gram126_run32 : Option (Grid 12) := box30300_14_gram126_run32Rows.map Grid.ofRows
private theorem box30300_14_gram126_run32_eq : (box30300_14_gram126_run0.bind (run row30300Orientation.signs 32 0x653232105398329893b731b721b67196b376b385b28561849864856496549154815497637163536276a193613290316063a893b78196719697b5a1b5b2a5b385a265826571b475a476a1b361936190619051316075ba71ba74b9a6b896b863a853a8ba865486)) = box30300_14_gram126_run32 := by decide +kernel

private def box30300_14_gram126_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_14_gram126_run32.bind (run row30300Orientation.signs 19 0x653232105398329893b731b721b67196b376b385b28561849864856496549154815497637163))).map Grid.toRows)
private def box30300_14_gram126_run64 : Option (Grid 12) := box30300_14_gram126_run64Rows.map Grid.ofRows
private theorem box30300_14_gram126_run64_eq : (box30300_14_gram126_run32.bind (run row30300Orientation.signs 19 0x653232105398329893b731b721b67196b376b385b28561849864856496549154815497637163)) = box30300_14_gram126_run64 := by decide +kernel

private theorem box30300_14_gram126_run : box30300_14_gram112_right.bind (run row30300Orientation.signs 83 0x653232105398329893b731b721b67196b376b385b28561849864856496549154815497637163536276a193613290316063a893b78196719697b5a1b5b2a5b385a265826571b475a476a1b361936190619051316075ba71ba74b9a6b896b863a853a8ba86548697b5a1b5746571b475a4b1946184b86498646052506174b9a6b896b893b88196ba86b586a37697b561b5b865b4657465b194b5648564a6549654a25491548154) = box30300_14_gram126_run64 :=
  run_from_eq row30300Orientation.signs 32 51 0x653232105398329893b731b721b67196b376b385b28561849864856496549154815497637163536276a193613290316063a893b78196719697b5a1b5b2a5b385a265826571b475a476a1b361936190619051316075ba71ba74b9a6b896b863a853a8ba86548697b5a1b5746571b475a4b1946184b86498646052506174b9a6b896b893b88196ba86b586a37697b561b5b865b4657465b194b5648564a6549654a25491548154 box30300_14_gram126_run0_eq (run_from_eq row30300Orientation.signs 32 19 0x653232105398329893b731b721b67196b376b385b28561849864856496549154815497637163536276a193613290316063a893b78196719697b5a1b5b2a5b385a265826571b475a476a1b361936190619051316075ba71ba74b9a6b896b863a853a8ba865486 box30300_14_gram126_run32_eq (box30300_14_gram126_run64_eq))

def box30300_14_gram126 : Tree 12 := .close 83 0x653232105398329893b731b721b67196b376b385b28561849864856496549154815497637163536276a193613290316063a893b78196719697b5a1b5b2a5b385a265826571b475a476a1b361936190619051316075ba71ba74b9a6b896b863a853a8ba86548697b5a1b5746571b475a4b1946184b86498646052506174b9a6b896b893b88196ba86b586a37697b561b5b865b4657465b194b5648564a6549654a25491548154
private theorem box30300_14_gram126_checked : box30300_14_gram126.checkToFrom row30300Orientation.signs (fun _ => false) box30300_14_gram112_right = true :=
  Tree.checkToFrom_close_eq box30300_14_gram126_run (by decide +kernel)

def box30300_14_gram112 : Tree 12 := .split 1 0x5486 4 5 (86440907138940) box30300_14_gram113 box30300_14_gram126
private theorem box30300_14_gram112_checked : box30300_14_gram112.checkToFrom row30300Orientation.signs (fun _ => false) box30300_14_gram111_left = true :=
  Tree.checkToFrom_split_eq box30300_14_gram112_run box30300_14_gram112_left_eq box30300_14_gram112_right_eq box30300_14_gram113_checked box30300_14_gram126_checked

private def box30300_14_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_14_gram111_right.bind (run row30300Orientation.signs 1 0xb465))).map Grid.toRows)
private def box30300_14_gram127_run0 : Option (Grid 12) := box30300_14_gram127_run0Rows.map Grid.ofRows
private theorem box30300_14_gram127_run0_eq : (box30300_14_gram111_right.bind (run row30300Orientation.signs 1 0xb465)) = box30300_14_gram127_run0 := by decide +kernel

private theorem box30300_14_gram127_run : box30300_14_gram111_right.bind (run row30300Orientation.signs 1 0xb465) = box30300_14_gram127_run0 :=
  box30300_14_gram127_run0_eq

def box30300_14_gram127 : Tree 12 := .close 1 0xb465
private theorem box30300_14_gram127_checked : box30300_14_gram127.checkToFrom row30300Orientation.signs (fun _ => false) box30300_14_gram111_right = true :=
  Tree.checkToFrom_close_eq box30300_14_gram127_run (by decide +kernel)

def box30300_14_gram111 : Tree 12 := .split 4 0xb194b465a6549154 5 6 (126370530328191) box30300_14_gram112 box30300_14_gram127
private theorem box30300_14_gram111_checked : box30300_14_gram111.checkToFrom row30300Orientation.signs (fun _ => false) box30300_14_gram109_right = true :=
  Tree.checkToFrom_split_eq box30300_14_gram111_run box30300_14_gram111_left_eq box30300_14_gram111_right_eq box30300_14_gram112_checked box30300_14_gram127_checked

def box30300_14_gram109 : Tree 12 := .split 2 0x85b6b165 4 5 (70695037946807) box30300_14_gram110 box30300_14_gram111
theorem box30300_14_gram109_checked : box30300_14_gram109.checkToFrom row30300Orientation.signs (fun _ => false) box30300_14_gram1_right = true :=
  Tree.checkToFrom_split_eq box30300_14_gram109_run box30300_14_gram109_left_eq box30300_14_gram109_right_eq box30300_14_gram110_checked box30300_14_gram111_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
