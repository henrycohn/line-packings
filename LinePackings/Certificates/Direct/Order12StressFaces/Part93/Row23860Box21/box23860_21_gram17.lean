module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box21.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box21.Bounds

/-! # Gram checks for row 23860 on coherence interval 21

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23860_21_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_21_gram7_right.bind (run row23860Orientation.signs 6 0x61b56052654161b061b5b051))).map Grid.toRows)
private def box23860_21_gram17_run0 : Option (Grid 12) := box23860_21_gram17_run0Rows.map Grid.ofRows
private theorem box23860_21_gram17_run0_eq : (box23860_21_gram7_right.bind (run row23860Orientation.signs 6 0x61b56052654161b061b5b051)) = box23860_21_gram17_run0 := by decide +kernel

private theorem box23860_21_gram17_run : box23860_21_gram7_right.bind (run row23860Orientation.signs 6 0x61b56052654161b061b5b051) = box23860_21_gram17_run0 :=
  box23860_21_gram17_run0_eq

private def box23860_21_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_21_gram17_run0 0 0 0 5 (177125676319359) false).map Grid.toRows)
private def box23860_21_gram17_left : Option (Grid 12) := box23860_21_gram17_leftRows.map Grid.ofRows
private theorem box23860_21_gram17_left_eq : splitChild? row23860Orientation.signs box23860_21_gram17_run0 0 0 0 5 (177125676319359) false = box23860_21_gram17_left := by decide +kernel

private def box23860_21_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_21_gram17_run0 0 0 0 5 (177125676319359) true).map Grid.toRows)
private def box23860_21_gram17_right : Option (Grid 12) := box23860_21_gram17_rightRows.map Grid.ofRows
private theorem box23860_21_gram17_right_eq : splitChild? row23860Orientation.signs box23860_21_gram17_run0 0 0 0 5 (177125676319359) true = box23860_21_gram17_right := by decide +kernel

private def box23860_21_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_21_gram17_left.bind (run row23860Orientation.signs 27 0x73854321753242512130712032107385753221303210738570536352753221303210738575322130321073856052b051405121505310))).map Grid.toRows)
private def box23860_21_gram18_run0 : Option (Grid 12) := box23860_21_gram18_run0Rows.map Grid.ofRows
private theorem box23860_21_gram18_run0_eq : (box23860_21_gram17_left.bind (run row23860Orientation.signs 27 0x73854321753242512130712032107385753221303210738570536352753221303210738575322130321073856052b051405121505310)) = box23860_21_gram18_run0 := by decide +kernel

private theorem box23860_21_gram18_run : box23860_21_gram17_left.bind (run row23860Orientation.signs 27 0x73854321753242512130712032107385753221303210738570536352753221303210738575322130321073856052b051405121505310) = box23860_21_gram18_run0 :=
  box23860_21_gram18_run0_eq

private def box23860_21_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_21_gram18_run0 0 0 1 11 (86591666550706) false).map Grid.toRows)
private def box23860_21_gram18_left : Option (Grid 12) := box23860_21_gram18_leftRows.map Grid.ofRows
private theorem box23860_21_gram18_left_eq : splitChild? row23860Orientation.signs box23860_21_gram18_run0 0 0 1 11 (86591666550706) false = box23860_21_gram18_left := by decide +kernel

private def box23860_21_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_21_gram18_run0 0 0 1 11 (86591666550706) true).map Grid.toRows)
private def box23860_21_gram18_right : Option (Grid 12) := box23860_21_gram18_rightRows.map Grid.ofRows
private theorem box23860_21_gram18_right_eq : splitChild? row23860Orientation.signs box23860_21_gram18_run0 0 0 1 11 (86591666550706) true = box23860_21_gram18_right := by decide +kernel

private def box23860_21_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_21_gram18_left.bind (run row23860Orientation.signs 32 0x2074704274a994a797a497534253954374a994a795b6738597a497537532b9609460954074a994a795b6738597a49753956260427532743285b165b1432161b0b9609460742095b67385425381536042753285b1923164b091b0b96043107385425381536042753285b143514251405164b07385815385b154b1b051))).map Grid.toRows)
private def box23860_21_gram19_run0 : Option (Grid 12) := box23860_21_gram19_run0Rows.map Grid.ofRows
private theorem box23860_21_gram19_run0_eq : (box23860_21_gram18_left.bind (run row23860Orientation.signs 32 0x2074704274a994a797a497534253954374a994a795b6738597a497537532b9609460954074a994a795b6738597a49753956260427532743285b165b1432161b0b9609460742095b67385425381536042753285b1923164b091b0b96043107385425381536042753285b143514251405164b07385815385b154b1b051)) = box23860_21_gram19_run0 := by decide +kernel

private def box23860_21_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_21_gram19_run0.bind (run row23860Orientation.signs 30 0x2074704274a994a797a497534253954374a994a795b6738597a497537532b9609460954074a994a795b6738597a49753956260427532743285b165b1))).map Grid.toRows)
private def box23860_21_gram19_run32 : Option (Grid 12) := box23860_21_gram19_run32Rows.map Grid.ofRows
private theorem box23860_21_gram19_run32_eq : (box23860_21_gram19_run0.bind (run row23860Orientation.signs 30 0x2074704274a994a797a497534253954374a994a795b6738597a497537532b9609460954074a994a795b6738597a49753956260427532743285b165b1)) = box23860_21_gram19_run32 := by decide +kernel

private theorem box23860_21_gram19_run : box23860_21_gram18_left.bind (run row23860Orientation.signs 62 0x2074704274a994a797a497534253954374a994a795b6738597a497537532b9609460954074a994a795b6738597a49753956260427532743285b165b1432161b0b9609460742095b67385425381536042753285b1923164b091b0b96043107385425381536042753285b143514251405164b07385815385b154b1b051) = box23860_21_gram19_run32 :=
  run_from_eq row23860Orientation.signs 32 30 0x2074704274a994a797a497534253954374a994a795b6738597a497537532b9609460954074a994a795b6738597a49753956260427532743285b165b1432161b0b9609460742095b67385425381536042753285b1923164b091b0b96043107385425381536042753285b143514251405164b07385815385b154b1b051 box23860_21_gram19_run0_eq (box23860_21_gram19_run32_eq)

def box23860_21_gram19 : Tree 12 := .close 62 0x2074704274a994a797a497534253954374a994a795b6738597a497537532b9609460954074a994a795b6738597a49753956260427532743285b165b1432161b0b9609460742095b67385425381536042753285b1923164b091b0b96043107385425381536042753285b143514251405164b07385815385b154b1b051
private theorem box23860_21_gram19_checked : box23860_21_gram19.checkToFrom row23860Orientation.signs (fun _ => false) box23860_21_gram18_left = true :=
  Tree.checkToFrom_close_eq box23860_21_gram19_run (by decide +kernel)

private def box23860_21_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_21_gram18_right.bind (run row23860Orientation.signs 32 0x63977395738597a49753954376426342753285b1762164b074a994a795b6738597a49753815360427532713285b1b960946095408130742074a994a795b6738580b497a49753425360427532743285b184b194b064b0b9609460954084307420431095b6738580b44253815360427532843285b184b143514251405194b064b0b96073858253425381536052753285b165b154b1b05161b0))).map Grid.toRows)
private def box23860_21_gram20_run0 : Option (Grid 12) := box23860_21_gram20_run0Rows.map Grid.ofRows
private theorem box23860_21_gram20_run0_eq : (box23860_21_gram18_right.bind (run row23860Orientation.signs 32 0x63977395738597a49753954376426342753285b1762164b074a994a795b6738597a49753815360427532713285b1b960946095408130742074a994a795b6738580b497a49753425360427532743285b184b194b064b0b9609460954084307420431095b6738580b44253815360427532843285b184b143514251405194b064b0b96073858253425381536052753285b165b154b1b05161b0)) = box23860_21_gram20_run0 := by decide +kernel

private def box23860_21_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_21_gram20_run0.bind (run row23860Orientation.signs 32 0x63977395738597a49753954376426342753285b1762164b074a994a795b6738597a49753815360427532713285b1b960946095408130742074a994a795b6738580b497a49753425360427532743285b184b194b064b0b960))).map Grid.toRows)
private def box23860_21_gram20_run32 : Option (Grid 12) := box23860_21_gram20_run32Rows.map Grid.ofRows
private theorem box23860_21_gram20_run32_eq : (box23860_21_gram20_run0.bind (run row23860Orientation.signs 32 0x63977395738597a49753954376426342753285b1762164b074a994a795b6738597a49753815360427532713285b1b960946095408130742074a994a795b6738580b497a49753425360427532743285b184b194b064b0b960)) = box23860_21_gram20_run32 := by decide +kernel

private def box23860_21_gram20_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_21_gram20_run32.bind (run row23860Orientation.signs 12 0x63977395738597a49753954376426342753285b1762164b0))).map Grid.toRows)
private def box23860_21_gram20_run64 : Option (Grid 12) := box23860_21_gram20_run64Rows.map Grid.ofRows
private theorem box23860_21_gram20_run64_eq : (box23860_21_gram20_run32.bind (run row23860Orientation.signs 12 0x63977395738597a49753954376426342753285b1762164b0)) = box23860_21_gram20_run64 := by decide +kernel

private theorem box23860_21_gram20_run : box23860_21_gram18_right.bind (run row23860Orientation.signs 76 0x63977395738597a49753954376426342753285b1762164b074a994a795b6738597a49753815360427532713285b1b960946095408130742074a994a795b6738580b497a49753425360427532743285b184b194b064b0b9609460954084307420431095b6738580b44253815360427532843285b184b143514251405194b064b0b96073858253425381536052753285b165b154b1b05161b0) = box23860_21_gram20_run64 :=
  run_from_eq row23860Orientation.signs 32 44 0x63977395738597a49753954376426342753285b1762164b074a994a795b6738597a49753815360427532713285b1b960946095408130742074a994a795b6738580b497a49753425360427532743285b184b194b064b0b9609460954084307420431095b6738580b44253815360427532843285b184b143514251405194b064b0b96073858253425381536052753285b165b154b1b05161b0 box23860_21_gram20_run0_eq (run_from_eq row23860Orientation.signs 32 12 0x63977395738597a49753954376426342753285b1762164b074a994a795b6738597a49753815360427532713285b1b960946095408130742074a994a795b6738580b497a49753425360427532743285b184b194b064b0b960 box23860_21_gram20_run32_eq (box23860_21_gram20_run64_eq))

def box23860_21_gram20 : Tree 12 := .close 76 0x63977395738597a49753954376426342753285b1762164b074a994a795b6738597a49753815360427532713285b1b960946095408130742074a994a795b6738580b497a49753425360427532743285b184b194b064b0b9609460954084307420431095b6738580b44253815360427532843285b184b143514251405194b064b0b96073858253425381536052753285b165b154b1b05161b0
private theorem box23860_21_gram20_checked : box23860_21_gram20.checkToFrom row23860Orientation.signs (fun _ => false) box23860_21_gram18_right = true :=
  Tree.checkToFrom_close_eq box23860_21_gram20_run (by decide +kernel)

def box23860_21_gram18 : Tree 12 := .split 27 0x73854321753242512130712032107385753221303210738570536352753221303210738575322130321073856052b051405121505310 1 11 (86591666550706) box23860_21_gram19 box23860_21_gram20
private theorem box23860_21_gram18_checked : box23860_21_gram18.checkToFrom row23860Orientation.signs (fun _ => false) box23860_21_gram17_left = true :=
  Tree.checkToFrom_split_eq box23860_21_gram18_run box23860_21_gram18_left_eq box23860_21_gram18_right_eq box23860_21_gram19_checked box23860_21_gram20_checked

private def box23860_21_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_21_gram17_right.bind (run row23860Orientation.signs 2 0x95305310))).map Grid.toRows)
private def box23860_21_gram21_run0 : Option (Grid 12) := box23860_21_gram21_run0Rows.map Grid.ofRows
private theorem box23860_21_gram21_run0_eq : (box23860_21_gram17_right.bind (run row23860Orientation.signs 2 0x95305310)) = box23860_21_gram21_run0 := by decide +kernel

private theorem box23860_21_gram21_run : box23860_21_gram17_right.bind (run row23860Orientation.signs 2 0x95305310) = box23860_21_gram21_run0 :=
  box23860_21_gram21_run0_eq

private def box23860_21_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_21_gram21_run0 0 0 1 11 (86591666550706) false).map Grid.toRows)
private def box23860_21_gram21_left : Option (Grid 12) := box23860_21_gram21_leftRows.map Grid.ofRows
private theorem box23860_21_gram21_left_eq : splitChild? row23860Orientation.signs box23860_21_gram21_run0 0 0 1 11 (86591666550706) false = box23860_21_gram21_left := by decide +kernel

private def box23860_21_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_21_gram21_run0 0 0 1 11 (86591666550706) true).map Grid.toRows)
private def box23860_21_gram21_right : Option (Grid 12) := box23860_21_gram21_rightRows.map Grid.ofRows
private theorem box23860_21_gram21_right_eq : splitChild? row23860Orientation.signs box23860_21_gram21_run0 0 0 1 11 (86591666550706) true = box23860_21_gram21_right := by decide +kernel

private def box23860_21_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_21_gram21_left.bind (run row23860Orientation.signs 20 0x738575327385753264b0324073854253753270323240738542534351405191b0b96085b154b1b051))).map Grid.toRows)
private def box23860_21_gram22_run0 : Option (Grid 12) := box23860_21_gram22_run0Rows.map Grid.ofRows
private theorem box23860_21_gram22_run0_eq : (box23860_21_gram21_left.bind (run row23860Orientation.signs 20 0x738575327385753264b0324073854253753270323240738542534351405191b0b96085b154b1b051)) = box23860_21_gram22_run0 := by decide +kernel

private theorem box23860_21_gram22_run : box23860_21_gram21_left.bind (run row23860Orientation.signs 20 0x738575327385753264b0324073854253753270323240738542534351405191b0b96085b154b1b051) = box23860_21_gram22_run0 :=
  box23860_21_gram22_run0_eq

private def box23860_21_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_21_gram22_run0 0 0 0 5 (182246676618595) false).map Grid.toRows)
private def box23860_21_gram22_left : Option (Grid 12) := box23860_21_gram22_leftRows.map Grid.ofRows
private theorem box23860_21_gram22_left_eq : splitChild? row23860Orientation.signs box23860_21_gram22_run0 0 0 0 5 (182246676618595) false = box23860_21_gram22_left := by decide +kernel

private def box23860_21_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_21_gram22_run0 0 0 0 5 (182246676618595) true).map Grid.toRows)
private def box23860_21_gram22_right : Option (Grid 12) := box23860_21_gram22_rightRows.map Grid.ofRows
private theorem box23860_21_gram22_right_eq : splitChild? row23860Orientation.signs box23860_21_gram22_run0 0 0 0 5 (182246676618595) true = box23860_21_gram22_right := by decide +kernel

private def box23860_21_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_21_gram22_left.bind (run row23860Orientation.signs 32 0x539795877395738597a4753285b1742074a994a7738597a498b397534253815395437532743285b194b0b9603240742073854253815360527532b3514351b051405195315310))).map Grid.toRows)
private def box23860_21_gram23_run0 : Option (Grid 12) := box23860_21_gram23_run0Rows.map Grid.ofRows
private theorem box23860_21_gram23_run0_eq : (box23860_21_gram22_left.bind (run row23860Orientation.signs 32 0x539795877395738597a4753285b1742074a994a7738597a498b397534253815395437532743285b194b0b9603240742073854253815360527532b3514351b051405195315310)) = box23860_21_gram23_run0 := by decide +kernel

private def box23860_21_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_21_gram23_run0.bind (run row23860Orientation.signs 3 0x539795877395))).map Grid.toRows)
private def box23860_21_gram23_run32 : Option (Grid 12) := box23860_21_gram23_run32Rows.map Grid.ofRows
private theorem box23860_21_gram23_run32_eq : (box23860_21_gram23_run0.bind (run row23860Orientation.signs 3 0x539795877395)) = box23860_21_gram23_run32 := by decide +kernel

private theorem box23860_21_gram23_run : box23860_21_gram22_left.bind (run row23860Orientation.signs 35 0x539795877395738597a4753285b1742074a994a7738597a498b397534253815395437532743285b194b0b9603240742073854253815360527532b3514351b051405195315310) = box23860_21_gram23_run32 :=
  run_from_eq row23860Orientation.signs 32 3 0x539795877395738597a4753285b1742074a994a7738597a498b397534253815395437532743285b194b0b9603240742073854253815360527532b3514351b051405195315310 box23860_21_gram23_run0_eq (box23860_21_gram23_run32_eq)

def box23860_21_gram23 : Tree 12 := .close 35 0x539795877395738597a4753285b1742074a994a7738597a498b397534253815395437532743285b194b0b9603240742073854253815360527532b3514351b051405195315310
private theorem box23860_21_gram23_checked : box23860_21_gram23.checkToFrom row23860Orientation.signs (fun _ => false) box23860_21_gram22_left = true :=
  Tree.checkToFrom_close_eq box23860_21_gram23_run (by decide +kernel)

private def box23860_21_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_21_gram22_right.bind (run row23860Orientation.signs 32 0x74a994a797a497539543753294b0b960742074a994a7738597a4975342539543904360427532743285b194b064b0b96032407420738542538153604275324351b051405195315310))).map Grid.toRows)
private def box23860_21_gram24_run0 : Option (Grid 12) := box23860_21_gram24_run0Rows.map Grid.ofRows
private theorem box23860_21_gram24_run0_eq : (box23860_21_gram22_right.bind (run row23860Orientation.signs 32 0x74a994a797a497539543753294b0b960742074a994a7738597a4975342539543904360427532743285b194b064b0b96032407420738542538153604275324351b051405195315310)) = box23860_21_gram24_run0 := by decide +kernel

private def box23860_21_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_21_gram24_run0.bind (run row23860Orientation.signs 4 0x74a994a797a49753))).map Grid.toRows)
private def box23860_21_gram24_run32 : Option (Grid 12) := box23860_21_gram24_run32Rows.map Grid.ofRows
private theorem box23860_21_gram24_run32_eq : (box23860_21_gram24_run0.bind (run row23860Orientation.signs 4 0x74a994a797a49753)) = box23860_21_gram24_run32 := by decide +kernel

private theorem box23860_21_gram24_run : box23860_21_gram22_right.bind (run row23860Orientation.signs 36 0x74a994a797a497539543753294b0b960742074a994a7738597a4975342539543904360427532743285b194b064b0b96032407420738542538153604275324351b051405195315310) = box23860_21_gram24_run32 :=
  run_from_eq row23860Orientation.signs 32 4 0x74a994a797a497539543753294b0b960742074a994a7738597a4975342539543904360427532743285b194b064b0b96032407420738542538153604275324351b051405195315310 box23860_21_gram24_run0_eq (box23860_21_gram24_run32_eq)

def box23860_21_gram24 : Tree 12 := .close 36 0x74a994a797a497539543753294b0b960742074a994a7738597a4975342539543904360427532743285b194b064b0b96032407420738542538153604275324351b051405195315310
private theorem box23860_21_gram24_checked : box23860_21_gram24.checkToFrom row23860Orientation.signs (fun _ => false) box23860_21_gram22_right = true :=
  Tree.checkToFrom_close_eq box23860_21_gram24_run (by decide +kernel)

def box23860_21_gram22 : Tree 12 := .split 20 0x738575327385753264b0324073854253753270323240738542534351405191b0b96085b154b1b051 0 5 (182246676618595) box23860_21_gram23 box23860_21_gram24
private theorem box23860_21_gram22_checked : box23860_21_gram22.checkToFrom row23860Orientation.signs (fun _ => false) box23860_21_gram21_left = true :=
  Tree.checkToFrom_split_eq box23860_21_gram22_run box23860_21_gram22_left_eq box23860_21_gram22_right_eq box23860_21_gram23_checked box23860_21_gram24_checked

private def box23860_21_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_21_gram21_right.bind (run row23860Orientation.signs 21 0x738575327385a0727532a243a3944253703294b0324042534351405191b0b9607385a5b485b154b1b051))).map Grid.toRows)
private def box23860_21_gram25_run0 : Option (Grid 12) := box23860_21_gram25_run0Rows.map Grid.ofRows
private theorem box23860_21_gram25_run0_eq : (box23860_21_gram21_right.bind (run row23860Orientation.signs 21 0x738575327385a0727532a243a3944253703294b0324042534351405191b0b9607385a5b485b154b1b051)) = box23860_21_gram25_run0 := by decide +kernel

private theorem box23860_21_gram25_run : box23860_21_gram21_right.bind (run row23860Orientation.signs 21 0x738575327385a0727532a243a3944253703294b0324042534351405191b0b9607385a5b485b154b1b051) = box23860_21_gram25_run0 :=
  box23860_21_gram25_run0_eq

private def box23860_21_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_21_gram25_run0 0 0 0 5 (182246676618595) false).map Grid.toRows)
private def box23860_21_gram25_left : Option (Grid 12) := box23860_21_gram25_leftRows.map Grid.ofRows
private theorem box23860_21_gram25_left_eq : splitChild? row23860Orientation.signs box23860_21_gram25_run0 0 0 0 5 (182246676618595) false = box23860_21_gram25_left := by decide +kernel

private def box23860_21_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_21_gram25_run0 0 0 0 5 (182246676618595) true).map Grid.toRows)
private def box23860_21_gram25_right : Option (Grid 12) := box23860_21_gram25_rightRows.map Grid.ofRows
private theorem box23860_21_gram25_right_eq : splitChild? row23860Orientation.signs box23860_21_gram25_run0 0 0 0 5 (182246676618595) true = box23860_21_gram25_right := by decide +kernel

private def box23860_21_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_21_gram25_left.bind (run row23860Orientation.signs 32 0x5397958797a573a5a39597857385a543a372753285b1a3b9a395738598b38153a5439543a243753285b194b0b960ba40a395738542538153a54395436052b3514351b05140515310))).map Grid.toRows)
private def box23860_21_gram26_run0 : Option (Grid 12) := box23860_21_gram26_run0Rows.map Grid.ofRows
private theorem box23860_21_gram26_run0_eq : (box23860_21_gram25_left.bind (run row23860Orientation.signs 32 0x5397958797a573a5a39597857385a543a372753285b1a3b9a395738598b38153a5439543a243753285b194b0b960ba40a395738542538153a54395436052b3514351b05140515310)) = box23860_21_gram26_run0 := by decide +kernel

private def box23860_21_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_21_gram26_run0.bind (run row23860Orientation.signs 4 0x5397958797a573a5))).map Grid.toRows)
private def box23860_21_gram26_run32 : Option (Grid 12) := box23860_21_gram26_run32Rows.map Grid.ofRows
private theorem box23860_21_gram26_run32_eq : (box23860_21_gram26_run0.bind (run row23860Orientation.signs 4 0x5397958797a573a5)) = box23860_21_gram26_run32 := by decide +kernel

private theorem box23860_21_gram26_run : box23860_21_gram25_left.bind (run row23860Orientation.signs 36 0x5397958797a573a5a39597857385a543a372753285b1a3b9a395738598b38153a5439543a243753285b194b0b960ba40a395738542538153a54395436052b3514351b05140515310) = box23860_21_gram26_run32 :=
  run_from_eq row23860Orientation.signs 32 4 0x5397958797a573a5a39597857385a543a372753285b1a3b9a395738598b38153a5439543a243753285b194b0b960ba40a395738542538153a54395436052b3514351b05140515310 box23860_21_gram26_run0_eq (box23860_21_gram26_run32_eq)

def box23860_21_gram26 : Tree 12 := .close 36 0x5397958797a573a5a39597857385a543a372753285b1a3b9a395738598b38153a5439543a243753285b194b0b960ba40a395738542538153a54395436052b3514351b05140515310
private theorem box23860_21_gram26_checked : box23860_21_gram26.checkToFrom row23860Orientation.signs (fun _ => false) box23860_21_gram25_left = true :=
  Tree.checkToFrom_close_eq box23860_21_gram26_run (by decide +kernel)

private def box23860_21_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_21_gram25_right.bind (run row23860Orientation.signs 32 0xa59895a7a597958797a5a895a87598b39753a54395437532a3b9a3957385a375a543753285b194b0b960ba403210a39573858153a543954360427532b3514351b051953121505310))).map Grid.toRows)
private def box23860_21_gram27_run0 : Option (Grid 12) := box23860_21_gram27_run0Rows.map Grid.ofRows
private theorem box23860_21_gram27_run0_eq : (box23860_21_gram25_right.bind (run row23860Orientation.signs 32 0xa59895a7a597958797a5a895a87598b39753a54395437532a3b9a3957385a375a543753285b194b0b960ba403210a39573858153a543954360427532b3514351b051953121505310)) = box23860_21_gram27_run0 := by decide +kernel

private def box23860_21_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_21_gram27_run0.bind (run row23860Orientation.signs 4 0xa59895a7a5979587))).map Grid.toRows)
private def box23860_21_gram27_run32 : Option (Grid 12) := box23860_21_gram27_run32Rows.map Grid.ofRows
private theorem box23860_21_gram27_run32_eq : (box23860_21_gram27_run0.bind (run row23860Orientation.signs 4 0xa59895a7a5979587)) = box23860_21_gram27_run32 := by decide +kernel

private theorem box23860_21_gram27_run : box23860_21_gram25_right.bind (run row23860Orientation.signs 36 0xa59895a7a597958797a5a895a87598b39753a54395437532a3b9a3957385a375a543753285b194b0b960ba403210a39573858153a543954360427532b3514351b051953121505310) = box23860_21_gram27_run32 :=
  run_from_eq row23860Orientation.signs 32 4 0xa59895a7a597958797a5a895a87598b39753a54395437532a3b9a3957385a375a543753285b194b0b960ba403210a39573858153a543954360427532b3514351b051953121505310 box23860_21_gram27_run0_eq (box23860_21_gram27_run32_eq)

def box23860_21_gram27 : Tree 12 := .close 36 0xa59895a7a597958797a5a895a87598b39753a54395437532a3b9a3957385a375a543753285b194b0b960ba403210a39573858153a543954360427532b3514351b051953121505310
private theorem box23860_21_gram27_checked : box23860_21_gram27.checkToFrom row23860Orientation.signs (fun _ => false) box23860_21_gram25_right = true :=
  Tree.checkToFrom_close_eq box23860_21_gram27_run (by decide +kernel)

def box23860_21_gram25 : Tree 12 := .split 21 0x738575327385a0727532a243a3944253703294b0324042534351405191b0b9607385a5b485b154b1b051 0 5 (182246676618595) box23860_21_gram26 box23860_21_gram27
private theorem box23860_21_gram25_checked : box23860_21_gram25.checkToFrom row23860Orientation.signs (fun _ => false) box23860_21_gram21_right = true :=
  Tree.checkToFrom_split_eq box23860_21_gram25_run box23860_21_gram25_left_eq box23860_21_gram25_right_eq box23860_21_gram26_checked box23860_21_gram27_checked

def box23860_21_gram21 : Tree 12 := .split 2 0x95305310 1 11 (86591666550706) box23860_21_gram22 box23860_21_gram25
private theorem box23860_21_gram21_checked : box23860_21_gram21.checkToFrom row23860Orientation.signs (fun _ => false) box23860_21_gram17_right = true :=
  Tree.checkToFrom_split_eq box23860_21_gram21_run box23860_21_gram21_left_eq box23860_21_gram21_right_eq box23860_21_gram22_checked box23860_21_gram25_checked

def box23860_21_gram17 : Tree 12 := .split 6 0x61b56052654161b061b5b051 0 5 (177125676319359) box23860_21_gram18 box23860_21_gram21
theorem box23860_21_gram17_checked : box23860_21_gram17.checkToFrom row23860Orientation.signs (fun _ => false) box23860_21_gram7_right = true :=
  Tree.checkToFrom_split_eq box23860_21_gram17_run box23860_21_gram17_left_eq box23860_21_gram17_right_eq box23860_21_gram18_checked box23860_21_gram21_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
