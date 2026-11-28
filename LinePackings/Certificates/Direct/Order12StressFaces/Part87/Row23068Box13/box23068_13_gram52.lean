module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box13.Bounds

/-! # Gram checks for row 23068 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23068_13_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_13_gram44_right.bind (run row23068Orientation.signs 3 0x61b5605265b0))).map Grid.toRows)
private def box23068_13_gram52_run0 : Option (Grid 12) := box23068_13_gram52_run0Rows.map Grid.ofRows
private theorem box23068_13_gram52_run0_eq : (box23068_13_gram44_right.bind (run row23068Orientation.signs 3 0x61b5605265b0)) = box23068_13_gram52_run0 := by decide +kernel

private theorem box23068_13_gram52_run : box23068_13_gram44_right.bind (run row23068Orientation.signs 3 0x61b5605265b0) = box23068_13_gram52_run0 :=
  box23068_13_gram52_run0_eq

private def box23068_13_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_13_gram52_run0 0 0 1 11 (77004384623842) false).map Grid.toRows)
private def box23068_13_gram52_left : Option (Grid 12) := box23068_13_gram52_leftRows.map Grid.ofRows
private theorem box23068_13_gram52_left_eq : splitChild? row23068Orientation.signs box23068_13_gram52_run0 0 0 1 11 (77004384623842) false = box23068_13_gram52_left := by decide +kernel

private def box23068_13_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_13_gram52_run0 0 0 1 11 (77004384623842) true).map Grid.toRows)
private def box23068_13_gram52_right : Option (Grid 12) := box23068_13_gram52_rightRows.map Grid.ofRows
private theorem box23068_13_gram52_right_eq : splitChild? row23068Orientation.signs box23068_13_gram52_run0 0 0 1 11 (77004384623842) true = box23068_13_gram52_right := by decide +kernel

private def box23068_13_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_13_gram52_left.bind (run row23068Orientation.signs 15 0x405154b1b460405186b154b143b091b061b0b490b960b460b31085b1b051))).map Grid.toRows)
private def box23068_13_gram53_run0 : Option (Grid 12) := box23068_13_gram53_run0Rows.map Grid.ofRows
private theorem box23068_13_gram53_run0_eq : (box23068_13_gram52_left.bind (run row23068Orientation.signs 15 0x405154b1b460405186b154b143b091b061b0b490b960b460b31085b1b051)) = box23068_13_gram53_run0 := by decide +kernel

private theorem box23068_13_gram53_run : box23068_13_gram52_left.bind (run row23068Orientation.signs 15 0x405154b1b460405186b154b143b091b061b0b490b960b460b31085b1b051) = box23068_13_gram53_run0 :=
  box23068_13_gram53_run0_eq

private def box23068_13_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_13_gram53_run0 0 0 0 5 (182108026427360) false).map Grid.toRows)
private def box23068_13_gram53_left : Option (Grid 12) := box23068_13_gram53_leftRows.map Grid.ofRows
private theorem box23068_13_gram53_left_eq : splitChild? row23068Orientation.signs box23068_13_gram53_run0 0 0 0 5 (182108026427360) false = box23068_13_gram53_left := by decide +kernel

private def box23068_13_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_13_gram53_run0 0 0 0 5 (182108026427360) true).map Grid.toRows)
private def box23068_13_gram53_right : Option (Grid 12) := box23068_13_gram53_rightRows.map Grid.ofRows
private theorem box23068_13_gram53_right_eq : splitChild? row23068Orientation.signs box23068_13_gram53_run0 0 0 0 5 (182108026427360) true = box23068_13_gram53_right := by decide +kernel

private def box23068_13_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_13_gram53_left.bind (run row23068Orientation.signs 32 0x732171a4a174a173713274b1b7217321a3b871a4a164ba32a132a6b1a3b8a164a273ba32a132a6b1a6b8a3b8a273ba32a132a3b8a1b4a273ba32a3b8a273ba71b751b490a3b8a1b471947453ba71b75143514051a1b4719474537532713286b154b1ba71435161b0b4904390b960b46032107194a18474536052b7327532713284b154b1b3514351b251b0514051b4603250215084305310))).map Grid.toRows)
private def box23068_13_gram54_run0 : Option (Grid 12) := box23068_13_gram54_run0Rows.map Grid.ofRows
private theorem box23068_13_gram54_run0_eq : (box23068_13_gram53_left.bind (run row23068Orientation.signs 32 0x732171a4a174a173713274b1b7217321a3b871a4a164ba32a132a6b1a3b8a164a273ba32a132a6b1a6b8a3b8a273ba32a132a3b8a1b4a273ba32a3b8a273ba71b751b490a3b8a1b471947453ba71b75143514051a1b4719474537532713286b154b1ba71435161b0b4904390b960b46032107194a18474536052b7327532713284b154b1b3514351b251b0514051b4603250215084305310)) = box23068_13_gram54_run0 := by decide +kernel

private def box23068_13_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_13_gram54_run0.bind (run row23068Orientation.signs 32 0x732171a4a174a173713274b1b7217321a3b871a4a164ba32a132a6b1a3b8a164a273ba32a132a6b1a6b8a3b8a273ba32a132a3b8a1b4a273ba32a3b8a273ba71b751b490a3b8a1b471947453ba71b75143514051a1b47194))).map Grid.toRows)
private def box23068_13_gram54_run32 : Option (Grid 12) := box23068_13_gram54_run32Rows.map Grid.ofRows
private theorem box23068_13_gram54_run32_eq : (box23068_13_gram54_run0.bind (run row23068Orientation.signs 32 0x732171a4a174a173713274b1b7217321a3b871a4a164ba32a132a6b1a3b8a164a273ba32a132a6b1a6b8a3b8a273ba32a132a3b8a1b4a273ba32a3b8a273ba71b751b490a3b8a1b471947453ba71b75143514051a1b47194)) = box23068_13_gram54_run32 := by decide +kernel

private def box23068_13_gram54_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_13_gram54_run32.bind (run row23068Orientation.signs 12 0x732171a4a174a173713274b1b7217321a3b871a4a164ba32))).map Grid.toRows)
private def box23068_13_gram54_run64 : Option (Grid 12) := box23068_13_gram54_run64Rows.map Grid.ofRows
private theorem box23068_13_gram54_run64_eq : (box23068_13_gram54_run32.bind (run row23068Orientation.signs 12 0x732171a4a174a173713274b1b7217321a3b871a4a164ba32)) = box23068_13_gram54_run64 := by decide +kernel

private theorem box23068_13_gram54_run : box23068_13_gram53_left.bind (run row23068Orientation.signs 76 0x732171a4a174a173713274b1b7217321a3b871a4a164ba32a132a6b1a3b8a164a273ba32a132a6b1a6b8a3b8a273ba32a132a3b8a1b4a273ba32a3b8a273ba71b751b490a3b8a1b471947453ba71b75143514051a1b4719474537532713286b154b1ba71435161b0b4904390b960b46032107194a18474536052b7327532713284b154b1b3514351b251b0514051b4603250215084305310) = box23068_13_gram54_run64 :=
  run_from_eq row23068Orientation.signs 32 44 0x732171a4a174a173713274b1b7217321a3b871a4a164ba32a132a6b1a3b8a164a273ba32a132a6b1a6b8a3b8a273ba32a132a3b8a1b4a273ba32a3b8a273ba71b751b490a3b8a1b471947453ba71b75143514051a1b4719474537532713286b154b1ba71435161b0b4904390b960b46032107194a18474536052b7327532713284b154b1b3514351b251b0514051b4603250215084305310 box23068_13_gram54_run0_eq (run_from_eq row23068Orientation.signs 32 12 0x732171a4a174a173713274b1b7217321a3b871a4a164ba32a132a6b1a3b8a164a273ba32a132a6b1a6b8a3b8a273ba32a132a3b8a1b4a273ba32a3b8a273ba71b751b490a3b8a1b471947453ba71b75143514051a1b47194 box23068_13_gram54_run32_eq (box23068_13_gram54_run64_eq))

def box23068_13_gram54 : Tree 12 := .close 76 0x732171a4a174a173713274b1b7217321a3b871a4a164ba32a132a6b1a3b8a164a273ba32a132a6b1a6b8a3b8a273ba32a132a3b8a1b4a273ba32a3b8a273ba71b751b490a3b8a1b471947453ba71b75143514051a1b4719474537532713286b154b1ba71435161b0b4904390b960b46032107194a18474536052b7327532713284b154b1b3514351b251b0514051b4603250215084305310
private theorem box23068_13_gram54_checked : box23068_13_gram54.checkToFrom row23068Orientation.signs (fun _ => false) box23068_13_gram53_left = true :=
  Tree.checkToFrom_close_eq box23068_13_gram54_run (by decide +kernel)

private def box23068_13_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_13_gram53_right.bind (run row23068Orientation.signs 32 0xa3b843a771a4a16487a3a27342737532a1327132a6b174b1ba71b7517321a3b871a4a164a273a132a6b1ba41a3b8a194a273ba32a132a9b8a6b8a3b8a273a953ba32a3b8a273ba32a532a3b8a273ba32a3b8a273ba32a3b8a273ba71b751a3b8a1b47194745354b1ba71b7514321b4904390b4604297a1b47194745354b1ba71b75140514321b49042977194a18498b37453b7327532713286b154b18461435140519531923191b061b0b4904390b960843032108253805354b1b351b251b0519541b460325021505310))).map Grid.toRows)
private def box23068_13_gram55_run0 : Option (Grid 12) := box23068_13_gram55_run0Rows.map Grid.ofRows
private theorem box23068_13_gram55_run0_eq : (box23068_13_gram53_right.bind (run row23068Orientation.signs 32 0xa3b843a771a4a16487a3a27342737532a1327132a6b174b1ba71b7517321a3b871a4a164a273a132a6b1ba41a3b8a194a273ba32a132a9b8a6b8a3b8a273a953ba32a3b8a273ba32a532a3b8a273ba32a3b8a273ba32a3b8a273ba71b751a3b8a1b47194745354b1ba71b7514321b4904390b4604297a1b47194745354b1ba71b75140514321b49042977194a18498b37453b7327532713286b154b18461435140519531923191b061b0b4904390b960843032108253805354b1b351b251b0519541b460325021505310)) = box23068_13_gram55_run0 := by decide +kernel

private def box23068_13_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_13_gram55_run0.bind (run row23068Orientation.signs 32 0xa3b843a771a4a16487a3a27342737532a1327132a6b174b1ba71b7517321a3b871a4a164a273a132a6b1ba41a3b8a194a273ba32a132a9b8a6b8a3b8a273a953ba32a3b8a273ba32a532a3b8a273ba32a3b8a273ba32a3b8a273ba71b751a3b8a1b47194745354b1ba71b7514321b4904390b4604297a1b47194745354b1ba71b75140514321b4904297))).map Grid.toRows)
private def box23068_13_gram55_run32 : Option (Grid 12) := box23068_13_gram55_run32Rows.map Grid.ofRows
private theorem box23068_13_gram55_run32_eq : (box23068_13_gram55_run0.bind (run row23068Orientation.signs 32 0xa3b843a771a4a16487a3a27342737532a1327132a6b174b1ba71b7517321a3b871a4a164a273a132a6b1ba41a3b8a194a273ba32a132a9b8a6b8a3b8a273a953ba32a3b8a273ba32a532a3b8a273ba32a3b8a273ba32a3b8a273ba71b751a3b8a1b47194745354b1ba71b7514321b4904390b4604297a1b47194745354b1ba71b75140514321b4904297)) = box23068_13_gram55_run32 := by decide +kernel

private def box23068_13_gram55_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_13_gram55_run32.bind (run row23068Orientation.signs 32 0xa3b843a771a4a16487a3a27342737532a1327132a6b174b1ba71b7517321a3b871a4a164a273a132a6b1ba41a3b8a194a273ba32a132a9b8a6b8a3b8a273a953ba32a3b8a273ba32a532))).map Grid.toRows)
private def box23068_13_gram55_run64 : Option (Grid 12) := box23068_13_gram55_run64Rows.map Grid.ofRows
private theorem box23068_13_gram55_run64_eq : (box23068_13_gram55_run32.bind (run row23068Orientation.signs 32 0xa3b843a771a4a16487a3a27342737532a1327132a6b174b1ba71b7517321a3b871a4a164a273a132a6b1ba41a3b8a194a273ba32a132a9b8a6b8a3b8a273a953ba32a3b8a273ba32a532)) = box23068_13_gram55_run64 := by decide +kernel

private def box23068_13_gram55_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_13_gram55_run64.bind (run row23068Orientation.signs 5 0xa3b843a771a4a16487a3))).map Grid.toRows)
private def box23068_13_gram55_run96 : Option (Grid 12) := box23068_13_gram55_run96Rows.map Grid.ofRows
private theorem box23068_13_gram55_run96_eq : (box23068_13_gram55_run64.bind (run row23068Orientation.signs 5 0xa3b843a771a4a16487a3)) = box23068_13_gram55_run96 := by decide +kernel

private theorem box23068_13_gram55_run : box23068_13_gram53_right.bind (run row23068Orientation.signs 101 0xa3b843a771a4a16487a3a27342737532a1327132a6b174b1ba71b7517321a3b871a4a164a273a132a6b1ba41a3b8a194a273ba32a132a9b8a6b8a3b8a273a953ba32a3b8a273ba32a532a3b8a273ba32a3b8a273ba32a3b8a273ba71b751a3b8a1b47194745354b1ba71b7514321b4904390b4604297a1b47194745354b1ba71b75140514321b49042977194a18498b37453b7327532713286b154b18461435140519531923191b061b0b4904390b960843032108253805354b1b351b251b0519541b460325021505310) = box23068_13_gram55_run96 :=
  run_from_eq row23068Orientation.signs 32 69 0xa3b843a771a4a16487a3a27342737532a1327132a6b174b1ba71b7517321a3b871a4a164a273a132a6b1ba41a3b8a194a273ba32a132a9b8a6b8a3b8a273a953ba32a3b8a273ba32a532a3b8a273ba32a3b8a273ba32a3b8a273ba71b751a3b8a1b47194745354b1ba71b7514321b4904390b4604297a1b47194745354b1ba71b75140514321b49042977194a18498b37453b7327532713286b154b18461435140519531923191b061b0b4904390b960843032108253805354b1b351b251b0519541b460325021505310 box23068_13_gram55_run0_eq (run_from_eq row23068Orientation.signs 32 37 0xa3b843a771a4a16487a3a27342737532a1327132a6b174b1ba71b7517321a3b871a4a164a273a132a6b1ba41a3b8a194a273ba32a132a9b8a6b8a3b8a273a953ba32a3b8a273ba32a532a3b8a273ba32a3b8a273ba32a3b8a273ba71b751a3b8a1b47194745354b1ba71b7514321b4904390b4604297a1b47194745354b1ba71b75140514321b4904297 box23068_13_gram55_run32_eq (run_from_eq row23068Orientation.signs 32 5 0xa3b843a771a4a16487a3a27342737532a1327132a6b174b1ba71b7517321a3b871a4a164a273a132a6b1ba41a3b8a194a273ba32a132a9b8a6b8a3b8a273a953ba32a3b8a273ba32a532 box23068_13_gram55_run64_eq (box23068_13_gram55_run96_eq)))

private def box23068_13_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_13_gram55_run96 0 0 1 11 (73481378015162) false).map Grid.toRows)
private def box23068_13_gram55_left : Option (Grid 12) := box23068_13_gram55_leftRows.map Grid.ofRows
private theorem box23068_13_gram55_left_eq : splitChild? row23068Orientation.signs box23068_13_gram55_run96 0 0 1 11 (73481378015162) false = box23068_13_gram55_left := by decide +kernel

private def box23068_13_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_13_gram55_run96 0 0 1 11 (73481378015162) true).map Grid.toRows)
private def box23068_13_gram55_right : Option (Grid 12) := box23068_13_gram55_rightRows.map Grid.ofRows
private theorem box23068_13_gram55_right_eq : splitChild? row23068Orientation.signs box23068_13_gram55_run96 0 0 1 11 (73481378015162) true = box23068_13_gram55_right := by decide +kernel

private def box23068_13_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_13_gram55_left.bind (run row23068Orientation.signs 8 0x804384a243a243718271745142317321))).map Grid.toRows)
private def box23068_13_gram56_run0 : Option (Grid 12) := box23068_13_gram56_run0Rows.map Grid.ofRows
private theorem box23068_13_gram56_run0_eq : (box23068_13_gram55_left.bind (run row23068Orientation.signs 8 0x804384a243a243718271745142317321)) = box23068_13_gram56_run0 := by decide +kernel

private theorem box23068_13_gram56_run : box23068_13_gram55_left.bind (run row23068Orientation.signs 8 0x804384a243a243718271745142317321) = box23068_13_gram56_run0 :=
  box23068_13_gram56_run0_eq

def box23068_13_gram56 : Tree 12 := .close 8 0x804384a243a243718271745142317321
private theorem box23068_13_gram56_checked : box23068_13_gram56.checkToFrom row23068Orientation.signs (fun _ => false) box23068_13_gram55_left = true :=
  Tree.checkToFrom_close_eq box23068_13_gram56_run (by decide +kernel)

private def box23068_13_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_13_gram55_right.bind (run row23068Orientation.signs 8 0x804384a243a243718271745142317321))).map Grid.toRows)
private def box23068_13_gram57_run0 : Option (Grid 12) := box23068_13_gram57_run0Rows.map Grid.ofRows
private theorem box23068_13_gram57_run0_eq : (box23068_13_gram55_right.bind (run row23068Orientation.signs 8 0x804384a243a243718271745142317321)) = box23068_13_gram57_run0 := by decide +kernel

private theorem box23068_13_gram57_run : box23068_13_gram55_right.bind (run row23068Orientation.signs 8 0x804384a243a243718271745142317321) = box23068_13_gram57_run0 :=
  box23068_13_gram57_run0_eq

def box23068_13_gram57 : Tree 12 := .close 8 0x804384a243a243718271745142317321
private theorem box23068_13_gram57_checked : box23068_13_gram57.checkToFrom row23068Orientation.signs (fun _ => false) box23068_13_gram55_right = true :=
  Tree.checkToFrom_close_eq box23068_13_gram57_run (by decide +kernel)

def box23068_13_gram55 : Tree 12 := .split 101 0xa3b843a771a4a16487a3a27342737532a1327132a6b174b1ba71b7517321a3b871a4a164a273a132a6b1ba41a3b8a194a273ba32a132a9b8a6b8a3b8a273a953ba32a3b8a273ba32a532a3b8a273ba32a3b8a273ba32a3b8a273ba71b751a3b8a1b47194745354b1ba71b7514321b4904390b4604297a1b47194745354b1ba71b75140514321b49042977194a18498b37453b7327532713286b154b18461435140519531923191b061b0b4904390b960843032108253805354b1b351b251b0519541b460325021505310 1 11 (73481378015162) box23068_13_gram56 box23068_13_gram57
private theorem box23068_13_gram55_checked : box23068_13_gram55.checkToFrom row23068Orientation.signs (fun _ => false) box23068_13_gram53_right = true :=
  Tree.checkToFrom_split_eq box23068_13_gram55_run box23068_13_gram55_left_eq box23068_13_gram55_right_eq box23068_13_gram56_checked box23068_13_gram57_checked

def box23068_13_gram53 : Tree 12 := .split 15 0x405154b1b460405186b154b143b091b061b0b490b960b460b31085b1b051 0 5 (182108026427360) box23068_13_gram54 box23068_13_gram55
private theorem box23068_13_gram53_checked : box23068_13_gram53.checkToFrom row23068Orientation.signs (fun _ => false) box23068_13_gram52_left = true :=
  Tree.checkToFrom_split_eq box23068_13_gram53_run box23068_13_gram53_left_eq box23068_13_gram53_right_eq box23068_13_gram54_checked box23068_13_gram55_checked

private def box23068_13_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_13_gram52_right.bind (run row23068Orientation.signs 11 0x54b1b460405154b143b091b0b490b960b460b310b051))).map Grid.toRows)
private def box23068_13_gram58_run0 : Option (Grid 12) := box23068_13_gram58_run0Rows.map Grid.ofRows
private theorem box23068_13_gram58_run0_eq : (box23068_13_gram52_right.bind (run row23068Orientation.signs 11 0x54b1b460405154b143b091b0b490b960b460b310b051)) = box23068_13_gram58_run0 := by decide +kernel

private theorem box23068_13_gram58_run : box23068_13_gram52_right.bind (run row23068Orientation.signs 11 0x54b1b460405154b143b091b0b490b960b460b310b051) = box23068_13_gram58_run0 :=
  box23068_13_gram58_run0_eq

private def box23068_13_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_13_gram58_run0 0 0 0 5 (182108026427360) false).map Grid.toRows)
private def box23068_13_gram58_left : Option (Grid 12) := box23068_13_gram58_leftRows.map Grid.ofRows
private theorem box23068_13_gram58_left_eq : splitChild? row23068Orientation.signs box23068_13_gram58_run0 0 0 0 5 (182108026427360) false = box23068_13_gram58_left := by decide +kernel

private def box23068_13_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_13_gram58_run0 0 0 0 5 (182108026427360) true).map Grid.toRows)
private def box23068_13_gram58_right : Option (Grid 12) := box23068_13_gram58_rightRows.map Grid.ofRows
private theorem box23068_13_gram58_right_eq : splitChild? row23068Orientation.signs box23068_13_gram58_run0 0 0 0 5 (182108026427360) true = box23068_13_gram58_right := by decide +kernel

private def box23068_13_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_13_gram58_left.bind (run row23068Orientation.signs 32 0x42a3a273427343a24371a27142317321a3b871a443a2ba32a132a3b8a273ba32a3b84297a273ba32a3b8a1b4a273ba71b751b4907450b740a3b8a1b471947094ba71b75140517450b740a1b47194709475327132703254b142b1ba71923191b0b490b960b46074503210429771947094a18474536052b732753271327032b3514351b251b05140513250215084305310))).map Grid.toRows)
private def box23068_13_gram59_run0 : Option (Grid 12) := box23068_13_gram59_run0Rows.map Grid.ofRows
private theorem box23068_13_gram59_run0_eq : (box23068_13_gram58_left.bind (run row23068Orientation.signs 32 0x42a3a273427343a24371a27142317321a3b871a443a2ba32a132a3b8a273ba32a3b84297a273ba32a3b8a1b4a273ba71b751b4907450b740a3b8a1b471947094ba71b75140517450b740a1b47194709475327132703254b142b1ba71923191b0b490b960b46074503210429771947094a18474536052b732753271327032b3514351b251b05140513250215084305310)) = box23068_13_gram59_run0 := by decide +kernel

private def box23068_13_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_13_gram59_run0.bind (run row23068Orientation.signs 32 0x42a3a273427343a24371a27142317321a3b871a443a2ba32a132a3b8a273ba32a3b84297a273ba32a3b8a1b4a273ba71b751b4907450b740a3b8a1b471947094ba71b75140517450b740a1b471947094))).map Grid.toRows)
private def box23068_13_gram59_run32 : Option (Grid 12) := box23068_13_gram59_run32Rows.map Grid.ofRows
private theorem box23068_13_gram59_run32_eq : (box23068_13_gram59_run0.bind (run row23068Orientation.signs 32 0x42a3a273427343a24371a27142317321a3b871a443a2ba32a132a3b8a273ba32a3b84297a273ba32a3b8a1b4a273ba71b751b4907450b740a3b8a1b471947094ba71b75140517450b740a1b471947094)) = box23068_13_gram59_run32 := by decide +kernel

private def box23068_13_gram59_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_13_gram59_run32.bind (run row23068Orientation.signs 8 0x42a3a273427343a24371a27142317321))).map Grid.toRows)
private def box23068_13_gram59_run64 : Option (Grid 12) := box23068_13_gram59_run64Rows.map Grid.ofRows
private theorem box23068_13_gram59_run64_eq : (box23068_13_gram59_run32.bind (run row23068Orientation.signs 8 0x42a3a273427343a24371a27142317321)) = box23068_13_gram59_run64 := by decide +kernel

private theorem box23068_13_gram59_run : box23068_13_gram58_left.bind (run row23068Orientation.signs 72 0x42a3a273427343a24371a27142317321a3b871a443a2ba32a132a3b8a273ba32a3b84297a273ba32a3b8a1b4a273ba71b751b4907450b740a3b8a1b471947094ba71b75140517450b740a1b47194709475327132703254b142b1ba71923191b0b490b960b46074503210429771947094a18474536052b732753271327032b3514351b251b05140513250215084305310) = box23068_13_gram59_run64 :=
  run_from_eq row23068Orientation.signs 32 40 0x42a3a273427343a24371a27142317321a3b871a443a2ba32a132a3b8a273ba32a3b84297a273ba32a3b8a1b4a273ba71b751b4907450b740a3b8a1b471947094ba71b75140517450b740a1b47194709475327132703254b142b1ba71923191b0b490b960b46074503210429771947094a18474536052b732753271327032b3514351b251b05140513250215084305310 box23068_13_gram59_run0_eq (run_from_eq row23068Orientation.signs 32 8 0x42a3a273427343a24371a27142317321a3b871a443a2ba32a132a3b8a273ba32a3b84297a273ba32a3b8a1b4a273ba71b751b4907450b740a3b8a1b471947094ba71b75140517450b740a1b471947094 box23068_13_gram59_run32_eq (box23068_13_gram59_run64_eq))

def box23068_13_gram59 : Tree 12 := .close 72 0x42a3a273427343a24371a27142317321a3b871a443a2ba32a132a3b8a273ba32a3b84297a273ba32a3b8a1b4a273ba71b751b4907450b740a3b8a1b471947094ba71b75140517450b740a1b47194709475327132703254b142b1ba71923191b0b490b960b46074503210429771947094a18474536052b732753271327032b3514351b251b05140513250215084305310
private theorem box23068_13_gram59_checked : box23068_13_gram59.checkToFrom row23068Orientation.signs (fun _ => false) box23068_13_gram58_left = true :=
  Tree.checkToFrom_close_eq box23068_13_gram59_run (by decide +kernel)

private def box23068_13_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_13_gram58_right.bind (run row23068Orientation.signs 32 0xa3424371a27132717451423154217321a3b871a4a1744273745343a27532a1327132ba71b75173214321a3b8429771a4a194a273ba32a132a9b8a3b8a273ba32a3b8a27342b1ba71b751a3b8a1b471947453ba71b75143214297a1b4719498b37453b7327532713254b1ba71b7519231432191b0b490b960321042977194a1847453b73275327132b3514351b251b051405192313250215084305310))).map Grid.toRows)
private def box23068_13_gram60_run0 : Option (Grid 12) := box23068_13_gram60_run0Rows.map Grid.ofRows
private theorem box23068_13_gram60_run0_eq : (box23068_13_gram58_right.bind (run row23068Orientation.signs 32 0xa3424371a27132717451423154217321a3b871a4a1744273745343a27532a1327132ba71b75173214321a3b8429771a4a194a273ba32a132a9b8a3b8a273ba32a3b8a27342b1ba71b751a3b8a1b471947453ba71b75143214297a1b4719498b37453b7327532713254b1ba71b7519231432191b0b490b960321042977194a1847453b73275327132b3514351b251b051405192313250215084305310)) = box23068_13_gram60_run0 := by decide +kernel

private def box23068_13_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_13_gram60_run0.bind (run row23068Orientation.signs 32 0xa3424371a27132717451423154217321a3b871a4a1744273745343a27532a1327132ba71b75173214321a3b8429771a4a194a273ba32a132a9b8a3b8a273ba32a3b8a27342b1ba71b751a3b8a1b471947453ba71b75143214297a1b4))).map Grid.toRows)
private def box23068_13_gram60_run32 : Option (Grid 12) := box23068_13_gram60_run32Rows.map Grid.ofRows
private theorem box23068_13_gram60_run32_eq : (box23068_13_gram60_run0.bind (run row23068Orientation.signs 32 0xa3424371a27132717451423154217321a3b871a4a1744273745343a27532a1327132ba71b75173214321a3b8429771a4a194a273ba32a132a9b8a3b8a273ba32a3b8a27342b1ba71b751a3b8a1b471947453ba71b75143214297a1b4)) = box23068_13_gram60_run32 := by decide +kernel

private def box23068_13_gram60_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_13_gram60_run32.bind (run row23068Orientation.signs 14 0xa3424371a27132717451423154217321a3b871a4a1744273745343a2))).map Grid.toRows)
private def box23068_13_gram60_run64 : Option (Grid 12) := box23068_13_gram60_run64Rows.map Grid.ofRows
private theorem box23068_13_gram60_run64_eq : (box23068_13_gram60_run32.bind (run row23068Orientation.signs 14 0xa3424371a27132717451423154217321a3b871a4a1744273745343a2)) = box23068_13_gram60_run64 := by decide +kernel

private theorem box23068_13_gram60_run : box23068_13_gram58_right.bind (run row23068Orientation.signs 78 0xa3424371a27132717451423154217321a3b871a4a1744273745343a27532a1327132ba71b75173214321a3b8429771a4a194a273ba32a132a9b8a3b8a273ba32a3b8a27342b1ba71b751a3b8a1b471947453ba71b75143214297a1b4719498b37453b7327532713254b1ba71b7519231432191b0b490b960321042977194a1847453b73275327132b3514351b251b051405192313250215084305310) = box23068_13_gram60_run64 :=
  run_from_eq row23068Orientation.signs 32 46 0xa3424371a27132717451423154217321a3b871a4a1744273745343a27532a1327132ba71b75173214321a3b8429771a4a194a273ba32a132a9b8a3b8a273ba32a3b8a27342b1ba71b751a3b8a1b471947453ba71b75143214297a1b4719498b37453b7327532713254b1ba71b7519231432191b0b490b960321042977194a1847453b73275327132b3514351b251b051405192313250215084305310 box23068_13_gram60_run0_eq (run_from_eq row23068Orientation.signs 32 14 0xa3424371a27132717451423154217321a3b871a4a1744273745343a27532a1327132ba71b75173214321a3b8429771a4a194a273ba32a132a9b8a3b8a273ba32a3b8a27342b1ba71b751a3b8a1b471947453ba71b75143214297a1b4 box23068_13_gram60_run32_eq (box23068_13_gram60_run64_eq))

def box23068_13_gram60 : Tree 12 := .close 78 0xa3424371a27132717451423154217321a3b871a4a1744273745343a27532a1327132ba71b75173214321a3b8429771a4a194a273ba32a132a9b8a3b8a273ba32a3b8a27342b1ba71b751a3b8a1b471947453ba71b75143214297a1b4719498b37453b7327532713254b1ba71b7519231432191b0b490b960321042977194a1847453b73275327132b3514351b251b051405192313250215084305310
private theorem box23068_13_gram60_checked : box23068_13_gram60.checkToFrom row23068Orientation.signs (fun _ => false) box23068_13_gram58_right = true :=
  Tree.checkToFrom_close_eq box23068_13_gram60_run (by decide +kernel)

def box23068_13_gram58 : Tree 12 := .split 11 0x54b1b460405154b143b091b0b490b960b460b310b051 0 5 (182108026427360) box23068_13_gram59 box23068_13_gram60
private theorem box23068_13_gram58_checked : box23068_13_gram58.checkToFrom row23068Orientation.signs (fun _ => false) box23068_13_gram52_right = true :=
  Tree.checkToFrom_split_eq box23068_13_gram58_run box23068_13_gram58_left_eq box23068_13_gram58_right_eq box23068_13_gram59_checked box23068_13_gram60_checked

def box23068_13_gram52 : Tree 12 := .split 3 0x61b5605265b0 1 11 (77004384623842) box23068_13_gram53 box23068_13_gram58
theorem box23068_13_gram52_checked : box23068_13_gram52.checkToFrom row23068Orientation.signs (fun _ => false) box23068_13_gram44_right = true :=
  Tree.checkToFrom_split_eq box23068_13_gram52_run box23068_13_gram52_left_eq box23068_13_gram52_right_eq box23068_13_gram53_checked box23068_13_gram58_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
