module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box04.Bounds

/-! # Gram checks for row 23817 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box23817_4_gram11_run : box23817_4_gram10_left.bind (run row23817Orientation.signs 0 0x0) = box23817_4_gram10_left :=
  run_from_zero row23817Orientation.signs 0 box23817_4_gram10_left

private def box23817_4_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_4_gram10_left 0 0 1 2 (80579323770462) false).map Grid.toRows)
private def box23817_4_gram11_left : Option (Grid 12) := box23817_4_gram11_leftRows.map Grid.ofRows
private theorem box23817_4_gram11_left_eq : splitChild? row23817Orientation.signs box23817_4_gram10_left 0 0 1 2 (80579323770462) false = box23817_4_gram11_left := by decide +kernel

private def box23817_4_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_4_gram10_left 0 0 1 2 (80579323770462) true).map Grid.toRows)
private def box23817_4_gram11_right : Option (Grid 12) := box23817_4_gram11_rightRows.map Grid.ofRows
private theorem box23817_4_gram11_right_eq : splitChild? row23817Orientation.signs box23817_4_gram10_left 0 0 1 2 (80579323770462) true = box23817_4_gram11_right := by decide +kernel

private def box23817_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_4_gram11_left.bind (run row23817Orientation.signs 4 0x6152605250212160))).map Grid.toRows)
private def box23817_4_gram12_run0 : Option (Grid 12) := box23817_4_gram12_run0Rows.map Grid.ofRows
private theorem box23817_4_gram12_run0_eq : (box23817_4_gram11_left.bind (run row23817Orientation.signs 4 0x6152605250212160)) = box23817_4_gram12_run0 := by decide +kernel

private theorem box23817_4_gram12_run : box23817_4_gram11_left.bind (run row23817Orientation.signs 4 0x6152605250212160) = box23817_4_gram12_run0 :=
  box23817_4_gram12_run0_eq

private def box23817_4_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_4_gram12_run0 0 0 0 7 (149345361670761) false).map Grid.toRows)
private def box23817_4_gram12_left : Option (Grid 12) := box23817_4_gram12_leftRows.map Grid.ofRows
private theorem box23817_4_gram12_left_eq : splitChild? row23817Orientation.signs box23817_4_gram12_run0 0 0 0 7 (149345361670761) false = box23817_4_gram12_left := by decide +kernel

private def box23817_4_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_4_gram12_run0 0 0 0 7 (149345361670761) true).map Grid.toRows)
private def box23817_4_gram12_right : Option (Grid 12) := box23817_4_gram12_rightRows.map Grid.ofRows
private theorem box23817_4_gram12_right_eq : splitChild? row23817Orientation.signs box23817_4_gram12_run0 0 0 0 7 (149345361670761) true = box23817_4_gram12_right := by decide +kernel

private theorem box23817_4_gram13_run : box23817_4_gram12_left.bind (run row23817Orientation.signs 0 0x0) = box23817_4_gram12_left :=
  run_from_zero row23817Orientation.signs 0 box23817_4_gram12_left

private def box23817_4_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_4_gram12_left 0 0 1 2 (66828598277819) false).map Grid.toRows)
private def box23817_4_gram13_left : Option (Grid 12) := box23817_4_gram13_leftRows.map Grid.ofRows
private theorem box23817_4_gram13_left_eq : splitChild? row23817Orientation.signs box23817_4_gram12_left 0 0 1 2 (66828598277819) false = box23817_4_gram13_left := by decide +kernel

private def box23817_4_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_4_gram12_left 0 0 1 2 (66828598277819) true).map Grid.toRows)
private def box23817_4_gram13_right : Option (Grid 12) := box23817_4_gram13_rightRows.map Grid.ofRows
private theorem box23817_4_gram13_right_eq : splitChild? row23817Orientation.signs box23817_4_gram12_left 0 0 1 2 (66828598277819) true = box23817_4_gram13_right := by decide +kernel

private def box23817_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_4_gram13_left.bind (run row23817Orientation.signs 26 0xa693a672a3727362631076a9a396a296a671a6419231976071602160762091626352605232519231502191602160732061203210))).map Grid.toRows)
private def box23817_4_gram14_run0 : Option (Grid 12) := box23817_4_gram14_run0Rows.map Grid.ofRows
private theorem box23817_4_gram14_run0_eq : (box23817_4_gram13_left.bind (run row23817Orientation.signs 26 0xa693a672a3727362631076a9a396a296a671a6419231976071602160762091626352605232519231502191602160732061203210)) = box23817_4_gram14_run0 := by decide +kernel

private theorem box23817_4_gram14_run : box23817_4_gram13_left.bind (run row23817Orientation.signs 26 0xa693a672a3727362631076a9a396a296a671a6419231976071602160762091626352605232519231502191602160732061203210) = box23817_4_gram14_run0 :=
  box23817_4_gram14_run0_eq

def box23817_4_gram14 : Tree 12 := .close 26 0xa693a672a3727362631076a9a396a296a671a6419231976071602160762091626352605232519231502191602160732061203210
private theorem box23817_4_gram14_checked : box23817_4_gram14.checkToFrom row23817Orientation.signs (fun _ => false) box23817_4_gram13_left = true :=
  Tree.checkToFrom_close_eq box23817_4_gram14_run (by decide +kernel)

private def box23817_4_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_4_gram13_right.bind (run row23817Orientation.signs 14 0x91629231432191624261425192319160635261526052532150213210))).map Grid.toRows)
private def box23817_4_gram15_run0 : Option (Grid 12) := box23817_4_gram15_run0Rows.map Grid.ofRows
private theorem box23817_4_gram15_run0_eq : (box23817_4_gram13_right.bind (run row23817Orientation.signs 14 0x91629231432191624261425192319160635261526052532150213210)) = box23817_4_gram15_run0 := by decide +kernel

private theorem box23817_4_gram15_run : box23817_4_gram13_right.bind (run row23817Orientation.signs 14 0x91629231432191624261425192319160635261526052532150213210) = box23817_4_gram15_run0 :=
  box23817_4_gram15_run0_eq

private def box23817_4_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_4_gram15_run0 0 0 0 7 (139963744837025) false).map Grid.toRows)
private def box23817_4_gram15_left : Option (Grid 12) := box23817_4_gram15_leftRows.map Grid.ofRows
private theorem box23817_4_gram15_left_eq : splitChild? row23817Orientation.signs box23817_4_gram15_run0 0 0 0 7 (139963744837025) false = box23817_4_gram15_left := by decide +kernel

private def box23817_4_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_4_gram15_run0 0 0 0 7 (139963744837025) true).map Grid.toRows)
private def box23817_4_gram15_right : Option (Grid 12) := box23817_4_gram15_rightRows.map Grid.ofRows
private theorem box23817_4_gram15_right_eq : splitChild? row23817Orientation.signs box23817_4_gram15_run0 0 0 0 7 (139963744837025) true = box23817_4_gram15_right := by decide +kernel

private def box23817_4_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_4_gram15_left.bind (run row23817Orientation.signs 14 0xa693a672a37276a9a396a29697537532a67192317621732176207120))).map Grid.toRows)
private def box23817_4_gram16_run0 : Option (Grid 12) := box23817_4_gram16_run0Rows.map Grid.ofRows
private theorem box23817_4_gram16_run0_eq : (box23817_4_gram15_left.bind (run row23817Orientation.signs 14 0xa693a672a37276a9a396a29697537532a67192317621732176207120)) = box23817_4_gram16_run0 := by decide +kernel

private theorem box23817_4_gram16_run : box23817_4_gram15_left.bind (run row23817Orientation.signs 14 0xa693a672a37276a9a396a29697537532a67192317621732176207120) = box23817_4_gram16_run0 :=
  box23817_4_gram16_run0_eq

def box23817_4_gram16 : Tree 12 := .close 14 0xa693a672a37276a9a396a29697537532a67192317621732176207120
private theorem box23817_4_gram16_checked : box23817_4_gram16.checkToFrom row23817Orientation.signs (fun _ => false) box23817_4_gram15_left = true :=
  Tree.checkToFrom_close_eq box23817_4_gram16_run (by decide +kernel)

private def box23817_4_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_4_gram15_right.bind (run row23817Orientation.signs 20 0xa096a076904376a094a0a690a670a096a076a693a372a072a396a296a67192317621732176207120))).map Grid.toRows)
private def box23817_4_gram17_run0 : Option (Grid 12) := box23817_4_gram17_run0Rows.map Grid.ofRows
private theorem box23817_4_gram17_run0_eq : (box23817_4_gram15_right.bind (run row23817Orientation.signs 20 0xa096a076904376a094a0a690a670a096a076a693a372a072a396a296a67192317621732176207120)) = box23817_4_gram17_run0 := by decide +kernel

private theorem box23817_4_gram17_run : box23817_4_gram15_right.bind (run row23817Orientation.signs 20 0xa096a076904376a094a0a690a670a096a076a693a372a072a396a296a67192317621732176207120) = box23817_4_gram17_run0 :=
  box23817_4_gram17_run0_eq

def box23817_4_gram17 : Tree 12 := .close 20 0xa096a076904376a094a0a690a670a096a076a693a372a072a396a296a67192317621732176207120
private theorem box23817_4_gram17_checked : box23817_4_gram17.checkToFrom row23817Orientation.signs (fun _ => false) box23817_4_gram15_right = true :=
  Tree.checkToFrom_close_eq box23817_4_gram17_run (by decide +kernel)

def box23817_4_gram15 : Tree 12 := .split 14 0x91629231432191624261425192319160635261526052532150213210 0 7 (139963744837025) box23817_4_gram16 box23817_4_gram17
private theorem box23817_4_gram15_checked : box23817_4_gram15.checkToFrom row23817Orientation.signs (fun _ => false) box23817_4_gram13_right = true :=
  Tree.checkToFrom_split_eq box23817_4_gram15_run box23817_4_gram15_left_eq box23817_4_gram15_right_eq box23817_4_gram16_checked box23817_4_gram17_checked

def box23817_4_gram13 : Tree 12 := .split 0 0x0 1 2 (66828598277819) box23817_4_gram14 box23817_4_gram15
private theorem box23817_4_gram13_checked : box23817_4_gram13.checkToFrom row23817Orientation.signs (fun _ => false) box23817_4_gram12_left = true :=
  Tree.checkToFrom_split_eq box23817_4_gram13_run box23817_4_gram13_left_eq box23817_4_gram13_right_eq box23817_4_gram14_checked box23817_4_gram15_checked

private def box23817_4_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_4_gram12_right.bind (run row23817Orientation.signs 4 0x7621716076217120))).map Grid.toRows)
private def box23817_4_gram18_run0 : Option (Grid 12) := box23817_4_gram18_run0Rows.map Grid.ofRows
private theorem box23817_4_gram18_run0_eq : (box23817_4_gram12_right.bind (run row23817Orientation.signs 4 0x7621716076217120)) = box23817_4_gram18_run0 := by decide +kernel

private theorem box23817_4_gram18_run : box23817_4_gram12_right.bind (run row23817Orientation.signs 4 0x7621716076217120) = box23817_4_gram18_run0 :=
  box23817_4_gram18_run0_eq

private def box23817_4_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_4_gram18_run0 0 0 1 2 (66828598277819) false).map Grid.toRows)
private def box23817_4_gram18_left : Option (Grid 12) := box23817_4_gram18_leftRows.map Grid.ofRows
private theorem box23817_4_gram18_left_eq : splitChild? row23817Orientation.signs box23817_4_gram18_run0 0 0 1 2 (66828598277819) false = box23817_4_gram18_left := by decide +kernel

private def box23817_4_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_4_gram18_run0 0 0 1 2 (66828598277819) true).map Grid.toRows)
private def box23817_4_gram18_right : Option (Grid 12) := box23817_4_gram18_rightRows.map Grid.ofRows
private theorem box23817_4_gram18_right_eq : splitChild? row23817Orientation.signs box23817_4_gram18_run0 0 0 1 2 (66828598277819) true = box23817_4_gram18_right := by decide +kernel

private def box23817_4_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_4_gram18_left.bind (run row23817Orientation.signs 32 0x704242714261406164b074a994a797a47461b0614061762194b064b09760b1607160762094a7b963b063b382b3626052b1328271746140617621502164b097607160216076206310b063b382605281328271762150217160216076206310605232517621b3215021b1607160216061204210))).map Grid.toRows)
private def box23817_4_gram19_run0 : Option (Grid 12) := box23817_4_gram19_run0Rows.map Grid.ofRows
private theorem box23817_4_gram19_run0_eq : (box23817_4_gram18_left.bind (run row23817Orientation.signs 32 0x704242714261406164b074a994a797a47461b0614061762194b064b09760b1607160762094a7b963b063b382b3626052b1328271746140617621502164b097607160216076206310b063b382605281328271762150217160216076206310605232517621b3215021b1607160216061204210)) = box23817_4_gram19_run0 := by decide +kernel

private def box23817_4_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_4_gram19_run0.bind (run row23817Orientation.signs 25 0x704242714261406164b074a994a797a47461b0614061762194b064b09760b1607160762094a7b963b063b382b3626052b132))).map Grid.toRows)
private def box23817_4_gram19_run32 : Option (Grid 12) := box23817_4_gram19_run32Rows.map Grid.ofRows
private theorem box23817_4_gram19_run32_eq : (box23817_4_gram19_run0.bind (run row23817Orientation.signs 25 0x704242714261406164b074a994a797a47461b0614061762194b064b09760b1607160762094a7b963b063b382b3626052b132)) = box23817_4_gram19_run32 := by decide +kernel

private theorem box23817_4_gram19_run : box23817_4_gram18_left.bind (run row23817Orientation.signs 57 0x704242714261406164b074a994a797a47461b0614061762194b064b09760b1607160762094a7b963b063b382b3626052b1328271746140617621502164b097607160216076206310b063b382605281328271762150217160216076206310605232517621b3215021b1607160216061204210) = box23817_4_gram19_run32 :=
  run_from_eq row23817Orientation.signs 32 25 0x704242714261406164b074a994a797a47461b0614061762194b064b09760b1607160762094a7b963b063b382b3626052b1328271746140617621502164b097607160216076206310b063b382605281328271762150217160216076206310605232517621b3215021b1607160216061204210 box23817_4_gram19_run0_eq (box23817_4_gram19_run32_eq)

def box23817_4_gram19 : Tree 12 := .close 57 0x704242714261406164b074a994a797a47461b0614061762194b064b09760b1607160762094a7b963b063b382b3626052b1328271746140617621502164b097607160216076206310b063b382605281328271762150217160216076206310605232517621b3215021b1607160216061204210
private theorem box23817_4_gram19_checked : box23817_4_gram19.checkToFrom row23817Orientation.signs (fun _ => false) box23817_4_gram18_left = true :=
  Tree.checkToFrom_close_eq box23817_4_gram19_run (by decide +kernel)

private def box23817_4_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_4_gram18_right.bind (run row23817Orientation.signs 10 0x546142614251a641916061526052b32150213210))).map Grid.toRows)
private def box23817_4_gram20_run0 : Option (Grid 12) := box23817_4_gram20_run0Rows.map Grid.ofRows
private theorem box23817_4_gram20_run0_eq : (box23817_4_gram18_right.bind (run row23817Orientation.signs 10 0x546142614251a641916061526052b32150213210)) = box23817_4_gram20_run0 := by decide +kernel

private theorem box23817_4_gram20_run : box23817_4_gram18_right.bind (run row23817Orientation.signs 10 0x546142614251a641916061526052b32150213210) = box23817_4_gram20_run0 :=
  box23817_4_gram20_run0_eq

private def box23817_4_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_4_gram20_run0 0 0 0 7 (158726978504497) false).map Grid.toRows)
private def box23817_4_gram20_left : Option (Grid 12) := box23817_4_gram20_leftRows.map Grid.ofRows
private theorem box23817_4_gram20_left_eq : splitChild? row23817Orientation.signs box23817_4_gram20_run0 0 0 0 7 (158726978504497) false = box23817_4_gram20_left := by decide +kernel

private def box23817_4_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_4_gram20_run0 0 0 0 7 (158726978504497) true).map Grid.toRows)
private def box23817_4_gram20_right : Option (Grid 12) := box23817_4_gram20_rightRows.map Grid.ofRows
private theorem box23817_4_gram20_right_eq : splitChild? row23817Orientation.signs box23817_4_gram20_run0 0 0 0 7 (158726978504497) true = box23817_4_gram20_right := by decide +kernel

private def box23817_4_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_4_gram20_left.bind (run row23817Orientation.signs 12 0x916292319162923191629231916292319162923191629231))).map Grid.toRows)
private def box23817_4_gram21_run0 : Option (Grid 12) := box23817_4_gram21_run0Rows.map Grid.ofRows
private theorem box23817_4_gram21_run0_eq : (box23817_4_gram20_left.bind (run row23817Orientation.signs 12 0x916292319162923191629231916292319162923191629231)) = box23817_4_gram21_run0 := by decide +kernel

private theorem box23817_4_gram21_run : box23817_4_gram20_left.bind (run row23817Orientation.signs 12 0x916292319162923191629231916292319162923191629231) = box23817_4_gram21_run0 :=
  box23817_4_gram21_run0_eq

private def box23817_4_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_4_gram21_run0 0 0 1 2 (73703961024140) false).map Grid.toRows)
private def box23817_4_gram21_left : Option (Grid 12) := box23817_4_gram21_leftRows.map Grid.ofRows
private theorem box23817_4_gram21_left_eq : splitChild? row23817Orientation.signs box23817_4_gram21_run0 0 0 1 2 (73703961024140) false = box23817_4_gram21_left := by decide +kernel

private def box23817_4_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_4_gram21_run0 0 0 1 2 (73703961024140) true).map Grid.toRows)
private def box23817_4_gram21_right : Option (Grid 12) := box23817_4_gram21_rightRows.map Grid.ofRows
private theorem box23817_4_gram21_right_eq : splitChild? row23817Orientation.signs box23817_4_gram21_run0 0 0 1 2 (73703961024140) true = box23817_4_gram21_right := by decide +kernel

private def box23817_4_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_4_gram21_left.bind (run row23817Orientation.signs 32 0x814384b243b281b2b382b142843282714361b261426164b064a0a69063a9b098a096a076a693b96398639853b382a372b13281328032a6718671827140617621b3216321a396a296b382b182b16263526152605285328132a67164718271b0614251923176217321632153214321502171203210))).map Grid.toRows)
private def box23817_4_gram22_run0 : Option (Grid 12) := box23817_4_gram22_run0Rows.map Grid.ofRows
private theorem box23817_4_gram22_run0_eq : (box23817_4_gram21_left.bind (run row23817Orientation.signs 32 0x814384b243b281b2b382b142843282714361b261426164b064a0a69063a9b098a096a076a693b96398639853b382a372b13281328032a6718671827140617621b3216321a396a296b382b182b16263526152605285328132a67164718271b0614251923176217321632153214321502171203210)) = box23817_4_gram22_run0 := by decide +kernel

private def box23817_4_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_4_gram22_run0.bind (run row23817Orientation.signs 26 0x814384b243b281b2b382b142843282714361b261426164b064a0a69063a9b098a096a076a693b96398639853b382a372b1328132))).map Grid.toRows)
private def box23817_4_gram22_run32 : Option (Grid 12) := box23817_4_gram22_run32Rows.map Grid.ofRows
private theorem box23817_4_gram22_run32_eq : (box23817_4_gram22_run0.bind (run row23817Orientation.signs 26 0x814384b243b281b2b382b142843282714361b261426164b064a0a69063a9b098a096a076a693b96398639853b382a372b1328132)) = box23817_4_gram22_run32 := by decide +kernel

private theorem box23817_4_gram22_run : box23817_4_gram21_left.bind (run row23817Orientation.signs 58 0x814384b243b281b2b382b142843282714361b261426164b064a0a69063a9b098a096a076a693b96398639853b382a372b13281328032a6718671827140617621b3216321a396a296b382b182b16263526152605285328132a67164718271b0614251923176217321632153214321502171203210) = box23817_4_gram22_run32 :=
  run_from_eq row23817Orientation.signs 32 26 0x814384b243b281b2b382b142843282714361b261426164b064a0a69063a9b098a096a076a693b96398639853b382a372b13281328032a6718671827140617621b3216321a396a296b382b182b16263526152605285328132a67164718271b0614251923176217321632153214321502171203210 box23817_4_gram22_run0_eq (box23817_4_gram22_run32_eq)

def box23817_4_gram22 : Tree 12 := .close 58 0x814384b243b281b2b382b142843282714361b261426164b064a0a69063a9b098a096a076a693b96398639853b382a372b13281328032a6718671827140617621b3216321a396a296b382b182b16263526152605285328132a67164718271b0614251923176217321632153214321502171203210
private theorem box23817_4_gram22_checked : box23817_4_gram22.checkToFrom row23817Orientation.signs (fun _ => false) box23817_4_gram21_left = true :=
  Tree.checkToFrom_close_eq box23817_4_gram22_run (by decide +kernel)

private def box23817_4_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_4_gram21_right.bind (run row23817Orientation.signs 19 0xa096a076a693a372a67176a9a396a2969753635261527532a671923176217321532171203210))).map Grid.toRows)
private def box23817_4_gram23_run0 : Option (Grid 12) := box23817_4_gram23_run0Rows.map Grid.ofRows
private theorem box23817_4_gram23_run0_eq : (box23817_4_gram21_right.bind (run row23817Orientation.signs 19 0xa096a076a693a372a67176a9a396a2969753635261527532a671923176217321532171203210)) = box23817_4_gram23_run0 := by decide +kernel

private theorem box23817_4_gram23_run : box23817_4_gram21_right.bind (run row23817Orientation.signs 19 0xa096a076a693a372a67176a9a396a2969753635261527532a671923176217321532171203210) = box23817_4_gram23_run0 :=
  box23817_4_gram23_run0_eq

def box23817_4_gram23 : Tree 12 := .close 19 0xa096a076a693a372a67176a9a396a2969753635261527532a671923176217321532171203210
private theorem box23817_4_gram23_checked : box23817_4_gram23.checkToFrom row23817Orientation.signs (fun _ => false) box23817_4_gram21_right = true :=
  Tree.checkToFrom_close_eq box23817_4_gram23_run (by decide +kernel)

def box23817_4_gram21 : Tree 12 := .split 12 0x916292319162923191629231916292319162923191629231 1 2 (73703961024140) box23817_4_gram22 box23817_4_gram23
private theorem box23817_4_gram21_checked : box23817_4_gram21.checkToFrom row23817Orientation.signs (fun _ => false) box23817_4_gram20_left = true :=
  Tree.checkToFrom_split_eq box23817_4_gram21_run box23817_4_gram21_left_eq box23817_4_gram21_right_eq box23817_4_gram22_checked box23817_4_gram23_checked

private def box23817_4_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_4_gram20_right.bind (run row23817Orientation.signs 10 0x64b0b061b132b382827171607621716076217160))).map Grid.toRows)
private def box23817_4_gram24_run0 : Option (Grid 12) := box23817_4_gram24_run0Rows.map Grid.ofRows
private theorem box23817_4_gram24_run0_eq : (box23817_4_gram20_right.bind (run row23817Orientation.signs 10 0x64b0b061b132b382827171607621716076217160)) = box23817_4_gram24_run0 := by decide +kernel

private theorem box23817_4_gram24_run : box23817_4_gram20_right.bind (run row23817Orientation.signs 10 0x64b0b061b132b382827171607621716076217160) = box23817_4_gram24_run0 :=
  box23817_4_gram24_run0_eq

private def box23817_4_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_4_gram24_run0 0 0 1 2 (73703961024140) false).map Grid.toRows)
private def box23817_4_gram24_left : Option (Grid 12) := box23817_4_gram24_leftRows.map Grid.ofRows
private theorem box23817_4_gram24_left_eq : splitChild? row23817Orientation.signs box23817_4_gram24_run0 0 0 1 2 (73703961024140) false = box23817_4_gram24_left := by decide +kernel

private def box23817_4_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_4_gram24_run0 0 0 1 2 (73703961024140) true).map Grid.toRows)
private def box23817_4_gram24_right : Option (Grid 12) := box23817_4_gram24_rightRows.map Grid.ofRows
private theorem box23817_4_gram24_right_eq : splitChild? row23817Orientation.signs box23817_4_gram24_run0 0 0 1 2 (73703961024140) true = box23817_4_gram24_right := by decide +kernel

private def box23817_4_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_4_gram24_left.bind (run row23817Orientation.signs 32 0xb732b741b32174a994a7b76597a4b382b532b1328271746194b064b094a7b963b263b0639753b382b362b16263526152605275328132827174617621732163215321502171203210))).map Grid.toRows)
private def box23817_4_gram25_run0 : Option (Grid 12) := box23817_4_gram25_run0Rows.map Grid.ofRows
private theorem box23817_4_gram25_run0_eq : (box23817_4_gram24_left.bind (run row23817Orientation.signs 32 0xb732b741b32174a994a7b76597a4b382b532b1328271746194b064b094a7b963b263b0639753b382b362b16263526152605275328132827174617621732163215321502171203210)) = box23817_4_gram25_run0 := by decide +kernel

private def box23817_4_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_4_gram25_run0.bind (run row23817Orientation.signs 4 0xb732b741b32174a9))).map Grid.toRows)
private def box23817_4_gram25_run32 : Option (Grid 12) := box23817_4_gram25_run32Rows.map Grid.ofRows
private theorem box23817_4_gram25_run32_eq : (box23817_4_gram25_run0.bind (run row23817Orientation.signs 4 0xb732b741b32174a9)) = box23817_4_gram25_run32 := by decide +kernel

private theorem box23817_4_gram25_run : box23817_4_gram24_left.bind (run row23817Orientation.signs 36 0xb732b741b32174a994a7b76597a4b382b532b1328271746194b064b094a7b963b263b0639753b382b362b16263526152605275328132827174617621732163215321502171203210) = box23817_4_gram25_run32 :=
  run_from_eq row23817Orientation.signs 32 4 0xb732b741b32174a994a7b76597a4b382b532b1328271746194b064b094a7b963b263b0639753b382b362b16263526152605275328132827174617621732163215321502171203210 box23817_4_gram25_run0_eq (box23817_4_gram25_run32_eq)

def box23817_4_gram25 : Tree 12 := .close 36 0xb732b741b32174a994a7b76597a4b382b532b1328271746194b064b094a7b963b263b0639753b382b362b16263526152605275328132827174617621732163215321502171203210
private theorem box23817_4_gram25_checked : box23817_4_gram25.checkToFrom row23817Orientation.signs (fun _ => false) box23817_4_gram24_left = true :=
  Tree.checkToFrom_close_eq box23817_4_gram25_run (by decide +kernel)

private def box23817_4_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_4_gram24_right.bind (run row23817Orientation.signs 32 0xb74174a994a7b76597a4b732b1327461b261762194b064b094a7b083b9639753b382b362b162b0626352615260527532803282717451405173215321502171203210))).map Grid.toRows)
private def box23817_4_gram26_run0 : Option (Grid 12) := box23817_4_gram26_run0Rows.map Grid.ofRows
private theorem box23817_4_gram26_run0_eq : (box23817_4_gram24_right.bind (run row23817Orientation.signs 32 0xb74174a994a7b76597a4b732b1327461b261762194b064b094a7b083b9639753b382b362b162b0626352615260527532803282717451405173215321502171203210)) = box23817_4_gram26_run0 := by decide +kernel

private def box23817_4_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_4_gram26_run0.bind (run row23817Orientation.signs 1 0xb741))).map Grid.toRows)
private def box23817_4_gram26_run32 : Option (Grid 12) := box23817_4_gram26_run32Rows.map Grid.ofRows
private theorem box23817_4_gram26_run32_eq : (box23817_4_gram26_run0.bind (run row23817Orientation.signs 1 0xb741)) = box23817_4_gram26_run32 := by decide +kernel

private theorem box23817_4_gram26_run : box23817_4_gram24_right.bind (run row23817Orientation.signs 33 0xb74174a994a7b76597a4b732b1327461b261762194b064b094a7b083b9639753b382b362b162b0626352615260527532803282717451405173215321502171203210) = box23817_4_gram26_run32 :=
  run_from_eq row23817Orientation.signs 32 1 0xb74174a994a7b76597a4b732b1327461b261762194b064b094a7b083b9639753b382b362b162b0626352615260527532803282717451405173215321502171203210 box23817_4_gram26_run0_eq (box23817_4_gram26_run32_eq)

def box23817_4_gram26 : Tree 12 := .close 33 0xb74174a994a7b76597a4b732b1327461b261762194b064b094a7b083b9639753b382b362b162b0626352615260527532803282717451405173215321502171203210
private theorem box23817_4_gram26_checked : box23817_4_gram26.checkToFrom row23817Orientation.signs (fun _ => false) box23817_4_gram24_right = true :=
  Tree.checkToFrom_close_eq box23817_4_gram26_run (by decide +kernel)

def box23817_4_gram24 : Tree 12 := .split 10 0x64b0b061b132b382827171607621716076217160 1 2 (73703961024140) box23817_4_gram25 box23817_4_gram26
private theorem box23817_4_gram24_checked : box23817_4_gram24.checkToFrom row23817Orientation.signs (fun _ => false) box23817_4_gram20_right = true :=
  Tree.checkToFrom_split_eq box23817_4_gram24_run box23817_4_gram24_left_eq box23817_4_gram24_right_eq box23817_4_gram25_checked box23817_4_gram26_checked

def box23817_4_gram20 : Tree 12 := .split 10 0x546142614251a641916061526052b32150213210 0 7 (158726978504497) box23817_4_gram21 box23817_4_gram24
private theorem box23817_4_gram20_checked : box23817_4_gram20.checkToFrom row23817Orientation.signs (fun _ => false) box23817_4_gram18_right = true :=
  Tree.checkToFrom_split_eq box23817_4_gram20_run box23817_4_gram20_left_eq box23817_4_gram20_right_eq box23817_4_gram21_checked box23817_4_gram24_checked

def box23817_4_gram18 : Tree 12 := .split 4 0x7621716076217120 1 2 (66828598277819) box23817_4_gram19 box23817_4_gram20
private theorem box23817_4_gram18_checked : box23817_4_gram18.checkToFrom row23817Orientation.signs (fun _ => false) box23817_4_gram12_right = true :=
  Tree.checkToFrom_split_eq box23817_4_gram18_run box23817_4_gram18_left_eq box23817_4_gram18_right_eq box23817_4_gram19_checked box23817_4_gram20_checked

def box23817_4_gram12 : Tree 12 := .split 4 0x6152605250212160 0 7 (149345361670761) box23817_4_gram13 box23817_4_gram18
private theorem box23817_4_gram12_checked : box23817_4_gram12.checkToFrom row23817Orientation.signs (fun _ => false) box23817_4_gram11_left = true :=
  Tree.checkToFrom_split_eq box23817_4_gram12_run box23817_4_gram12_left_eq box23817_4_gram12_right_eq box23817_4_gram13_checked box23817_4_gram18_checked

private def box23817_4_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_4_gram11_right.bind (run row23817Orientation.signs 15 0x615271324251321021303210546142612130321061522130321021303210))).map Grid.toRows)
private def box23817_4_gram27_run0 : Option (Grid 12) := box23817_4_gram27_run0Rows.map Grid.ofRows
private theorem box23817_4_gram27_run0_eq : (box23817_4_gram11_right.bind (run row23817Orientation.signs 15 0x615271324251321021303210546142612130321061522130321021303210)) = box23817_4_gram27_run0 := by decide +kernel

private theorem box23817_4_gram27_run : box23817_4_gram11_right.bind (run row23817Orientation.signs 15 0x615271324251321021303210546142612130321061522130321021303210) = box23817_4_gram27_run0 :=
  box23817_4_gram27_run0_eq

private def box23817_4_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_4_gram27_run0 0 0 0 7 (149345361670761) false).map Grid.toRows)
private def box23817_4_gram27_left : Option (Grid 12) := box23817_4_gram27_leftRows.map Grid.ofRows
private theorem box23817_4_gram27_left_eq : splitChild? row23817Orientation.signs box23817_4_gram27_run0 0 0 0 7 (149345361670761) false = box23817_4_gram27_left := by decide +kernel

private def box23817_4_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_4_gram27_run0 0 0 0 7 (149345361670761) true).map Grid.toRows)
private def box23817_4_gram27_right : Option (Grid 12) := box23817_4_gram27_rightRows.map Grid.ofRows
private theorem box23817_4_gram27_right_eq : splitChild? row23817Orientation.signs box23817_4_gram27_run0 0 0 0 7 (149345361670761) true = box23817_4_gram27_right := by decide +kernel

private def box23817_4_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_4_gram27_left.bind (run row23817Orientation.signs 6 0x94a774519753753273217120))).map Grid.toRows)
private def box23817_4_gram28_run0 : Option (Grid 12) := box23817_4_gram28_run0Rows.map Grid.ofRows
private theorem box23817_4_gram28_run0_eq : (box23817_4_gram27_left.bind (run row23817Orientation.signs 6 0x94a774519753753273217120)) = box23817_4_gram28_run0 := by decide +kernel

private theorem box23817_4_gram28_run : box23817_4_gram27_left.bind (run row23817Orientation.signs 6 0x94a774519753753273217120) = box23817_4_gram28_run0 :=
  box23817_4_gram28_run0_eq

private def box23817_4_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_4_gram28_run0 0 0 1 2 (90250779909041) false).map Grid.toRows)
private def box23817_4_gram28_left : Option (Grid 12) := box23817_4_gram28_leftRows.map Grid.ofRows
private theorem box23817_4_gram28_left_eq : splitChild? row23817Orientation.signs box23817_4_gram28_run0 0 0 1 2 (90250779909041) false = box23817_4_gram28_left := by decide +kernel

private def box23817_4_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_4_gram28_run0 0 0 1 2 (90250779909041) true).map Grid.toRows)
private def box23817_4_gram28_right : Option (Grid 12) := box23817_4_gram28_rightRows.map Grid.ofRows
private theorem box23817_4_gram28_right_eq : splitChild? row23817Orientation.signs box23817_4_gram28_run0 0 0 1 2 (90250779909041) true = box23817_4_gram28_right := by decide +kernel

private def box23817_4_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_4_gram28_left.bind (run row23817Orientation.signs 9 0x76a997537532a67176217321532171203210))).map Grid.toRows)
private def box23817_4_gram29_run0 : Option (Grid 12) := box23817_4_gram29_run0Rows.map Grid.ofRows
private theorem box23817_4_gram29_run0_eq : (box23817_4_gram28_left.bind (run row23817Orientation.signs 9 0x76a997537532a67176217321532171203210)) = box23817_4_gram29_run0 := by decide +kernel

private theorem box23817_4_gram29_run : box23817_4_gram28_left.bind (run row23817Orientation.signs 9 0x76a997537532a67176217321532171203210) = box23817_4_gram29_run0 :=
  box23817_4_gram29_run0_eq

def box23817_4_gram29 : Tree 12 := .close 9 0x76a997537532a67176217321532171203210
private theorem box23817_4_gram29_checked : box23817_4_gram29.checkToFrom row23817Orientation.signs (fun _ => false) box23817_4_gram28_left = true :=
  Tree.checkToFrom_close_eq box23817_4_gram29_run (by decide +kernel)

private def box23817_4_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_4_gram28_right.bind (run row23817Orientation.signs 23 0x743074a994a7738597a4975394537432547143714261745142514051853154217321532143215021213071203210))).map Grid.toRows)
private def box23817_4_gram30_run0 : Option (Grid 12) := box23817_4_gram30_run0Rows.map Grid.ofRows
private theorem box23817_4_gram30_run0_eq : (box23817_4_gram28_right.bind (run row23817Orientation.signs 23 0x743074a994a7738597a4975394537432547143714261745142514051853154217321532143215021213071203210)) = box23817_4_gram30_run0 := by decide +kernel

private theorem box23817_4_gram30_run : box23817_4_gram28_right.bind (run row23817Orientation.signs 23 0x743074a994a7738597a4975394537432547143714261745142514051853154217321532143215021213071203210) = box23817_4_gram30_run0 :=
  box23817_4_gram30_run0_eq

def box23817_4_gram30 : Tree 12 := .close 23 0x743074a994a7738597a4975394537432547143714261745142514051853154217321532143215021213071203210
private theorem box23817_4_gram30_checked : box23817_4_gram30.checkToFrom row23817Orientation.signs (fun _ => false) box23817_4_gram28_right = true :=
  Tree.checkToFrom_close_eq box23817_4_gram30_run (by decide +kernel)

def box23817_4_gram28 : Tree 12 := .split 6 0x94a774519753753273217120 1 2 (90250779909041) box23817_4_gram29 box23817_4_gram30
private theorem box23817_4_gram28_checked : box23817_4_gram28.checkToFrom row23817Orientation.signs (fun _ => false) box23817_4_gram27_left = true :=
  Tree.checkToFrom_split_eq box23817_4_gram28_run box23817_4_gram28_left_eq box23817_4_gram28_right_eq box23817_4_gram29_checked box23817_4_gram30_checked

private theorem box23817_4_gram31_run : box23817_4_gram27_right.bind (run row23817Orientation.signs 0 0x0) = box23817_4_gram27_right :=
  run_from_zero row23817Orientation.signs 0 box23817_4_gram27_right

private def box23817_4_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_4_gram27_right 0 0 1 2 (90250779909041) false).map Grid.toRows)
private def box23817_4_gram31_left : Option (Grid 12) := box23817_4_gram31_leftRows.map Grid.ofRows
private theorem box23817_4_gram31_left_eq : splitChild? row23817Orientation.signs box23817_4_gram27_right 0 0 1 2 (90250779909041) false = box23817_4_gram31_left := by decide +kernel

private def box23817_4_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_4_gram27_right 0 0 1 2 (90250779909041) true).map Grid.toRows)
private def box23817_4_gram31_right : Option (Grid 12) := box23817_4_gram31_rightRows.map Grid.ofRows
private theorem box23817_4_gram31_right_eq : splitChild? row23817Orientation.signs box23817_4_gram27_right 0 0 1 2 (90250779909041) true = box23817_4_gram31_right := by decide +kernel

private def box23817_4_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_4_gram31_left.bind (run row23817Orientation.signs 32 0x7432427143214270734074a994a797a4946074a994a797a464b09460b09894a797a49863867164b0b9609460b09894a7432164b0b960b098b9639863b38281328032867182714261b06174517621b3219753b182b362b062635261526052753281328271425140518231542173215321502171203210))).map Grid.toRows)
private def box23817_4_gram32_run0 : Option (Grid 12) := box23817_4_gram32_run0Rows.map Grid.ofRows
private theorem box23817_4_gram32_run0_eq : (box23817_4_gram31_left.bind (run row23817Orientation.signs 32 0x7432427143214270734074a994a797a4946074a994a797a464b09460b09894a797a49863867164b0b9609460b09894a7432164b0b960b098b9639863b38281328032867182714261b06174517621b3219753b182b362b062635261526052753281328271425140518231542173215321502171203210)) = box23817_4_gram32_run0 := by decide +kernel

private def box23817_4_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_4_gram32_run0.bind (run row23817Orientation.signs 27 0x7432427143214270734074a994a797a4946074a994a797a464b09460b09894a797a49863867164b0b9609460b09894a7432164b0b960))).map Grid.toRows)
private def box23817_4_gram32_run32 : Option (Grid 12) := box23817_4_gram32_run32Rows.map Grid.ofRows
private theorem box23817_4_gram32_run32_eq : (box23817_4_gram32_run0.bind (run row23817Orientation.signs 27 0x7432427143214270734074a994a797a4946074a994a797a464b09460b09894a797a49863867164b0b9609460b09894a7432164b0b960)) = box23817_4_gram32_run32 := by decide +kernel

private theorem box23817_4_gram32_run : box23817_4_gram31_left.bind (run row23817Orientation.signs 59 0x7432427143214270734074a994a797a4946074a994a797a464b09460b09894a797a49863867164b0b9609460b09894a7432164b0b960b098b9639863b38281328032867182714261b06174517621b3219753b182b362b062635261526052753281328271425140518231542173215321502171203210) = box23817_4_gram32_run32 :=
  run_from_eq row23817Orientation.signs 32 27 0x7432427143214270734074a994a797a4946074a994a797a464b09460b09894a797a49863867164b0b9609460b09894a7432164b0b960b098b9639863b38281328032867182714261b06174517621b3219753b182b362b062635261526052753281328271425140518231542173215321502171203210 box23817_4_gram32_run0_eq (box23817_4_gram32_run32_eq)

def box23817_4_gram32 : Tree 12 := .close 59 0x7432427143214270734074a994a797a4946074a994a797a464b09460b09894a797a49863867164b0b9609460b09894a7432164b0b960b098b9639863b38281328032867182714261b06174517621b3219753b182b362b062635261526052753281328271425140518231542173215321502171203210
private theorem box23817_4_gram32_checked : box23817_4_gram32.checkToFrom row23817Orientation.signs (fun _ => false) box23817_4_gram31_left = true :=
  Tree.checkToFrom_close_eq box23817_4_gram32_run (by decide +kernel)

private def box23817_4_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_4_gram31_right.bind (run row23817Orientation.signs 28 0x97a4746194b064b094a7b0838073b9639753b382b362b062635261526052b342753274514051823176215421732153215021213071203210))).map Grid.toRows)
private def box23817_4_gram33_run0 : Option (Grid 12) := box23817_4_gram33_run0Rows.map Grid.ofRows
private theorem box23817_4_gram33_run0_eq : (box23817_4_gram31_right.bind (run row23817Orientation.signs 28 0x97a4746194b064b094a7b0838073b9639753b382b362b062635261526052b342753274514051823176215421732153215021213071203210)) = box23817_4_gram33_run0 := by decide +kernel

private theorem box23817_4_gram33_run : box23817_4_gram31_right.bind (run row23817Orientation.signs 28 0x97a4746194b064b094a7b0838073b9639753b382b362b062635261526052b342753274514051823176215421732153215021213071203210) = box23817_4_gram33_run0 :=
  box23817_4_gram33_run0_eq

def box23817_4_gram33 : Tree 12 := .close 28 0x97a4746194b064b094a7b0838073b9639753b382b362b062635261526052b342753274514051823176215421732153215021213071203210
private theorem box23817_4_gram33_checked : box23817_4_gram33.checkToFrom row23817Orientation.signs (fun _ => false) box23817_4_gram31_right = true :=
  Tree.checkToFrom_close_eq box23817_4_gram33_run (by decide +kernel)

def box23817_4_gram31 : Tree 12 := .split 0 0x0 1 2 (90250779909041) box23817_4_gram32 box23817_4_gram33
private theorem box23817_4_gram31_checked : box23817_4_gram31.checkToFrom row23817Orientation.signs (fun _ => false) box23817_4_gram27_right = true :=
  Tree.checkToFrom_split_eq box23817_4_gram31_run box23817_4_gram31_left_eq box23817_4_gram31_right_eq box23817_4_gram32_checked box23817_4_gram33_checked

def box23817_4_gram27 : Tree 12 := .split 15 0x615271324251321021303210546142612130321061522130321021303210 0 7 (149345361670761) box23817_4_gram28 box23817_4_gram31
private theorem box23817_4_gram27_checked : box23817_4_gram27.checkToFrom row23817Orientation.signs (fun _ => false) box23817_4_gram11_right = true :=
  Tree.checkToFrom_split_eq box23817_4_gram27_run box23817_4_gram27_left_eq box23817_4_gram27_right_eq box23817_4_gram28_checked box23817_4_gram31_checked

def box23817_4_gram11 : Tree 12 := .split 0 0x0 1 2 (80579323770462) box23817_4_gram12 box23817_4_gram27
theorem box23817_4_gram11_checked : box23817_4_gram11.checkToFrom row23817Orientation.signs (fun _ => false) box23817_4_gram10_left = true :=
  Tree.checkToFrom_split_eq box23817_4_gram11_run box23817_4_gram11_left_eq box23817_4_gram11_right_eq box23817_4_gram12_checked box23817_4_gram27_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
