module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box05.Bounds

/-! # Gram checks for row 23817 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box23817_5_gram11_run : box23817_5_gram10_left.bind (run row23817Orientation.signs 0 0x0) = box23817_5_gram10_left :=
  run_from_zero row23817Orientation.signs 0 box23817_5_gram10_left

private def box23817_5_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_5_gram10_left 0 0 1 2 (81374361416043) false).map Grid.toRows)
private def box23817_5_gram11_left : Option (Grid 12) := box23817_5_gram11_leftRows.map Grid.ofRows
private theorem box23817_5_gram11_left_eq : splitChild? row23817Orientation.signs box23817_5_gram10_left 0 0 1 2 (81374361416043) false = box23817_5_gram11_left := by decide +kernel

private def box23817_5_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_5_gram10_left 0 0 1 2 (81374361416043) true).map Grid.toRows)
private def box23817_5_gram11_right : Option (Grid 12) := box23817_5_gram11_rightRows.map Grid.ofRows
private theorem box23817_5_gram11_right_eq : splitChild? row23817Orientation.signs box23817_5_gram10_left 0 0 1 2 (81374361416043) true = box23817_5_gram11_right := by decide +kernel

private def box23817_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_5_gram11_left.bind (run row23817Orientation.signs 2 0x60525021))).map Grid.toRows)
private def box23817_5_gram12_run0 : Option (Grid 12) := box23817_5_gram12_run0Rows.map Grid.ofRows
private theorem box23817_5_gram12_run0_eq : (box23817_5_gram11_left.bind (run row23817Orientation.signs 2 0x60525021)) = box23817_5_gram12_run0 := by decide +kernel

private theorem box23817_5_gram12_run : box23817_5_gram11_left.bind (run row23817Orientation.signs 2 0x60525021) = box23817_5_gram12_run0 :=
  box23817_5_gram12_run0_eq

private def box23817_5_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_5_gram12_run0 0 0 0 7 (149924835233965) false).map Grid.toRows)
private def box23817_5_gram12_left : Option (Grid 12) := box23817_5_gram12_leftRows.map Grid.ofRows
private theorem box23817_5_gram12_left_eq : splitChild? row23817Orientation.signs box23817_5_gram12_run0 0 0 0 7 (149924835233965) false = box23817_5_gram12_left := by decide +kernel

private def box23817_5_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_5_gram12_run0 0 0 0 7 (149924835233965) true).map Grid.toRows)
private def box23817_5_gram12_right : Option (Grid 12) := box23817_5_gram12_rightRows.map Grid.ofRows
private theorem box23817_5_gram12_right_eq : splitChild? row23817Orientation.signs box23817_5_gram12_run0 0 0 0 7 (149924835233965) true = box23817_5_gram12_right := by decide +kernel

private theorem box23817_5_gram13_run : box23817_5_gram12_left.bind (run row23817Orientation.signs 0 0x0) = box23817_5_gram12_left :=
  run_from_zero row23817Orientation.signs 0 box23817_5_gram12_left

private def box23817_5_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_5_gram12_left 0 0 1 2 (67724655268562) false).map Grid.toRows)
private def box23817_5_gram13_left : Option (Grid 12) := box23817_5_gram13_leftRows.map Grid.ofRows
private theorem box23817_5_gram13_left_eq : splitChild? row23817Orientation.signs box23817_5_gram12_left 0 0 1 2 (67724655268562) false = box23817_5_gram13_left := by decide +kernel

private def box23817_5_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_5_gram12_left 0 0 1 2 (67724655268562) true).map Grid.toRows)
private def box23817_5_gram13_right : Option (Grid 12) := box23817_5_gram13_rightRows.map Grid.ofRows
private theorem box23817_5_gram13_right_eq : splitChild? row23817Orientation.signs box23817_5_gram12_left 0 0 1 2 (67724655268562) true = box23817_5_gram13_right := by decide +kernel

private def box23817_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_5_gram13_left.bind (run row23817Orientation.signs 30 0xa096a076a693a372a671716076a9a396a2966052a671a641923176215021976071602160762073209163915363526052325153215021916021606120))).map Grid.toRows)
private def box23817_5_gram14_run0 : Option (Grid 12) := box23817_5_gram14_run0Rows.map Grid.ofRows
private theorem box23817_5_gram14_run0_eq : (box23817_5_gram13_left.bind (run row23817Orientation.signs 30 0xa096a076a693a372a671716076a9a396a2966052a671a641923176215021976071602160762073209163915363526052325153215021916021606120)) = box23817_5_gram14_run0 := by decide +kernel

private theorem box23817_5_gram14_run : box23817_5_gram13_left.bind (run row23817Orientation.signs 30 0xa096a076a693a372a671716076a9a396a2966052a671a641923176215021976071602160762073209163915363526052325153215021916021606120) = box23817_5_gram14_run0 :=
  box23817_5_gram14_run0_eq

def box23817_5_gram14 : Tree 12 := .close 30 0xa096a076a693a372a671716076a9a396a2966052a671a641923176215021976071602160762073209163915363526052325153215021916021606120
private theorem box23817_5_gram14_checked : box23817_5_gram14.checkToFrom row23817Orientation.signs (fun _ => false) box23817_5_gram13_left = true :=
  Tree.checkToFrom_close_eq box23817_5_gram14_run (by decide +kernel)

private def box23817_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_5_gram13_right.bind (run row23817Orientation.signs 10 0x91629231a6419160635261526052713250213210))).map Grid.toRows)
private def box23817_5_gram15_run0 : Option (Grid 12) := box23817_5_gram15_run0Rows.map Grid.ofRows
private theorem box23817_5_gram15_run0_eq : (box23817_5_gram13_right.bind (run row23817Orientation.signs 10 0x91629231a6419160635261526052713250213210)) = box23817_5_gram15_run0 := by decide +kernel

private theorem box23817_5_gram15_run : box23817_5_gram13_right.bind (run row23817Orientation.signs 10 0x91629231a6419160635261526052713250213210) = box23817_5_gram15_run0 :=
  box23817_5_gram15_run0_eq

private def box23817_5_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_5_gram15_run0 0 0 0 7 (140578224676274) false).map Grid.toRows)
private def box23817_5_gram15_left : Option (Grid 12) := box23817_5_gram15_leftRows.map Grid.ofRows
private theorem box23817_5_gram15_left_eq : splitChild? row23817Orientation.signs box23817_5_gram15_run0 0 0 0 7 (140578224676274) false = box23817_5_gram15_left := by decide +kernel

private def box23817_5_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_5_gram15_run0 0 0 0 7 (140578224676274) true).map Grid.toRows)
private def box23817_5_gram15_right : Option (Grid 12) := box23817_5_gram15_rightRows.map Grid.ofRows
private theorem box23817_5_gram15_right_eq : splitChild? row23817Orientation.signs box23817_5_gram15_run0 0 0 0 7 (140578224676274) true = box23817_5_gram15_right := by decide +kernel

private def box23817_5_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_5_gram15_left.bind (run row23817Orientation.signs 14 0xa096a076a693a37276a9a396a296a671923176217321976076207120))).map Grid.toRows)
private def box23817_5_gram16_run0 : Option (Grid 12) := box23817_5_gram16_run0Rows.map Grid.ofRows
private theorem box23817_5_gram16_run0_eq : (box23817_5_gram15_left.bind (run row23817Orientation.signs 14 0xa096a076a693a37276a9a396a296a671923176217321976076207120)) = box23817_5_gram16_run0 := by decide +kernel

private theorem box23817_5_gram16_run : box23817_5_gram15_left.bind (run row23817Orientation.signs 14 0xa096a076a693a37276a9a396a296a671923176217321976076207120) = box23817_5_gram16_run0 :=
  box23817_5_gram16_run0_eq

def box23817_5_gram16 : Tree 12 := .close 14 0xa096a076a693a37276a9a396a296a671923176217321976076207120
private theorem box23817_5_gram16_checked : box23817_5_gram16.checkToFrom row23817Orientation.signs (fun _ => false) box23817_5_gram15_left = true :=
  Tree.checkToFrom_close_eq box23817_5_gram16_run (by decide +kernel)

private def box23817_5_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_5_gram15_right.bind (run row23817Orientation.signs 20 0x706276a1a690a096a176a076a690a693a372a072a296a6719231a176916292317621732176207120))).map Grid.toRows)
private def box23817_5_gram17_run0 : Option (Grid 12) := box23817_5_gram17_run0Rows.map Grid.ofRows
private theorem box23817_5_gram17_run0_eq : (box23817_5_gram15_right.bind (run row23817Orientation.signs 20 0x706276a1a690a096a176a076a690a693a372a072a296a6719231a176916292317621732176207120)) = box23817_5_gram17_run0 := by decide +kernel

private theorem box23817_5_gram17_run : box23817_5_gram15_right.bind (run row23817Orientation.signs 20 0x706276a1a690a096a176a076a690a693a372a072a296a6719231a176916292317621732176207120) = box23817_5_gram17_run0 :=
  box23817_5_gram17_run0_eq

def box23817_5_gram17 : Tree 12 := .close 20 0x706276a1a690a096a176a076a690a693a372a072a296a6719231a176916292317621732176207120
private theorem box23817_5_gram17_checked : box23817_5_gram17.checkToFrom row23817Orientation.signs (fun _ => false) box23817_5_gram15_right = true :=
  Tree.checkToFrom_close_eq box23817_5_gram17_run (by decide +kernel)

def box23817_5_gram15 : Tree 12 := .split 10 0x91629231a6419160635261526052713250213210 0 7 (140578224676274) box23817_5_gram16 box23817_5_gram17
private theorem box23817_5_gram15_checked : box23817_5_gram15.checkToFrom row23817Orientation.signs (fun _ => false) box23817_5_gram13_right = true :=
  Tree.checkToFrom_split_eq box23817_5_gram15_run box23817_5_gram15_left_eq box23817_5_gram15_right_eq box23817_5_gram16_checked box23817_5_gram17_checked

def box23817_5_gram13 : Tree 12 := .split 0 0x0 1 2 (67724655268562) box23817_5_gram14 box23817_5_gram15
private theorem box23817_5_gram13_checked : box23817_5_gram13.checkToFrom row23817Orientation.signs (fun _ => false) box23817_5_gram12_left = true :=
  Tree.checkToFrom_split_eq box23817_5_gram13_run box23817_5_gram13_left_eq box23817_5_gram13_right_eq box23817_5_gram14_checked box23817_5_gram15_checked

private theorem box23817_5_gram18_run : box23817_5_gram12_right.bind (run row23817Orientation.signs 0 0x0) = box23817_5_gram12_right :=
  run_from_zero row23817Orientation.signs 0 box23817_5_gram12_right

private def box23817_5_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_5_gram12_right 0 0 1 2 (67724655268562) false).map Grid.toRows)
private def box23817_5_gram18_left : Option (Grid 12) := box23817_5_gram18_leftRows.map Grid.ofRows
private theorem box23817_5_gram18_left_eq : splitChild? row23817Orientation.signs box23817_5_gram12_right 0 0 1 2 (67724655268562) false = box23817_5_gram18_left := by decide +kernel

private def box23817_5_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_5_gram12_right 0 0 1 2 (67724655268562) true).map Grid.toRows)
private def box23817_5_gram18_right : Option (Grid 12) := box23817_5_gram18_rightRows.map Grid.ofRows
private theorem box23817_5_gram18_right_eq : splitChild? row23817Orientation.signs box23817_5_gram12_right 0 0 1 2 (67724655268562) true = box23817_5_gram18_right := by decide +kernel

private def box23817_5_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_5_gram18_left.bind (run row23817Orientation.signs 32 0x74a994a797a4746194b064b0976094a797a4b963b38282717461b261b061406190317621b32194b064b09760b160716021607620631094a7b963b382b36291626052b132813282717461b261b0614061923190317621502164b09760b1607160216076206310b063b38291626052b1328132827192317621502171602160b382916260528132827192317621b32150217160216076206352605232515021916021606120))).map Grid.toRows)
private def box23817_5_gram19_run0 : Option (Grid 12) := box23817_5_gram19_run0Rows.map Grid.ofRows
private theorem box23817_5_gram19_run0_eq : (box23817_5_gram18_left.bind (run row23817Orientation.signs 32 0x74a994a797a4746194b064b0976094a797a4b963b38282717461b261b061406190317621b32194b064b09760b160716021607620631094a7b963b382b36291626052b132813282717461b261b0614061923190317621502164b09760b1607160216076206310b063b38291626052b1328132827192317621502171602160b382916260528132827192317621b32150217160216076206352605232515021916021606120)) = box23817_5_gram19_run0 := by decide +kernel

private def box23817_5_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_5_gram19_run0.bind (run row23817Orientation.signs 32 0x74a994a797a4746194b064b0976094a797a4b963b38282717461b261b061406190317621b32194b064b09760b160716021607620631094a7b963b382b36291626052b132813282717461b261b0614061923190317621502164b09760b160716021607620))).map Grid.toRows)
private def box23817_5_gram19_run32 : Option (Grid 12) := box23817_5_gram19_run32Rows.map Grid.ofRows
private theorem box23817_5_gram19_run32_eq : (box23817_5_gram19_run0.bind (run row23817Orientation.signs 32 0x74a994a797a4746194b064b0976094a797a4b963b38282717461b261b061406190317621b32194b064b09760b160716021607620631094a7b963b382b36291626052b132813282717461b261b0614061923190317621502164b09760b160716021607620)) = box23817_5_gram19_run32 := by decide +kernel

private def box23817_5_gram19_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_5_gram19_run32.bind (run row23817Orientation.signs 18 0x74a994a797a4746194b064b0976094a797a4b963b38282717461b261b061406190317621))).map Grid.toRows)
private def box23817_5_gram19_run64 : Option (Grid 12) := box23817_5_gram19_run64Rows.map Grid.ofRows
private theorem box23817_5_gram19_run64_eq : (box23817_5_gram19_run32.bind (run row23817Orientation.signs 18 0x74a994a797a4746194b064b0976094a797a4b963b38282717461b261b061406190317621)) = box23817_5_gram19_run64 := by decide +kernel

private theorem box23817_5_gram19_run : box23817_5_gram18_left.bind (run row23817Orientation.signs 82 0x74a994a797a4746194b064b0976094a797a4b963b38282717461b261b061406190317621b32194b064b09760b160716021607620631094a7b963b382b36291626052b132813282717461b261b0614061923190317621502164b09760b1607160216076206310b063b38291626052b1328132827192317621502171602160b382916260528132827192317621b32150217160216076206352605232515021916021606120) = box23817_5_gram19_run64 :=
  run_from_eq row23817Orientation.signs 32 50 0x74a994a797a4746194b064b0976094a797a4b963b38282717461b261b061406190317621b32194b064b09760b160716021607620631094a7b963b382b36291626052b132813282717461b261b0614061923190317621502164b09760b1607160216076206310b063b38291626052b1328132827192317621502171602160b382916260528132827192317621b32150217160216076206352605232515021916021606120 box23817_5_gram19_run0_eq (run_from_eq row23817Orientation.signs 32 18 0x74a994a797a4746194b064b0976094a797a4b963b38282717461b261b061406190317621b32194b064b09760b160716021607620631094a7b963b382b36291626052b132813282717461b261b0614061923190317621502164b09760b160716021607620 box23817_5_gram19_run32_eq (box23817_5_gram19_run64_eq))

def box23817_5_gram19 : Tree 12 := .close 82 0x74a994a797a4746194b064b0976094a797a4b963b38282717461b261b061406190317621b32194b064b09760b160716021607620631094a7b963b382b36291626052b132813282717461b261b0614061923190317621502164b09760b1607160216076206310b063b38291626052b1328132827192317621502171602160b382916260528132827192317621b32150217160216076206352605232515021916021606120
private theorem box23817_5_gram19_checked : box23817_5_gram19.checkToFrom row23817Orientation.signs (fun _ => false) box23817_5_gram18_left = true :=
  Tree.checkToFrom_close_eq box23817_5_gram19_run (by decide +kernel)

private def box23817_5_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_5_gram18_right.bind (run row23817Orientation.signs 5 0x546191606152b3213210))).map Grid.toRows)
private def box23817_5_gram20_run0 : Option (Grid 12) := box23817_5_gram20_run0Rows.map Grid.ofRows
private theorem box23817_5_gram20_run0_eq : (box23817_5_gram18_right.bind (run row23817Orientation.signs 5 0x546191606152b3213210)) = box23817_5_gram20_run0 := by decide +kernel

private theorem box23817_5_gram20_run : box23817_5_gram18_right.bind (run row23817Orientation.signs 5 0x546191606152b3213210) = box23817_5_gram20_run0 :=
  box23817_5_gram20_run0_eq

private def box23817_5_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_5_gram20_run0 0 0 0 7 (159271445791656) false).map Grid.toRows)
private def box23817_5_gram20_left : Option (Grid 12) := box23817_5_gram20_leftRows.map Grid.ofRows
private theorem box23817_5_gram20_left_eq : splitChild? row23817Orientation.signs box23817_5_gram20_run0 0 0 0 7 (159271445791656) false = box23817_5_gram20_left := by decide +kernel

private def box23817_5_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_5_gram20_run0 0 0 0 7 (159271445791656) true).map Grid.toRows)
private def box23817_5_gram20_right : Option (Grid 12) := box23817_5_gram20_rightRows.map Grid.ofRows
private theorem box23817_5_gram20_right_eq : splitChild? row23817Orientation.signs box23817_5_gram20_run0 0 0 0 7 (159271445791656) true = box23817_5_gram20_right := by decide +kernel

private def box23817_5_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_5_gram20_left.bind (run row23817Orientation.signs 10 0x9162923191629231916292319162923191629231))).map Grid.toRows)
private def box23817_5_gram21_run0 : Option (Grid 12) := box23817_5_gram21_run0Rows.map Grid.ofRows
private theorem box23817_5_gram21_run0_eq : (box23817_5_gram20_left.bind (run row23817Orientation.signs 10 0x9162923191629231916292319162923191629231)) = box23817_5_gram21_run0 := by decide +kernel

private theorem box23817_5_gram21_run : box23817_5_gram20_left.bind (run row23817Orientation.signs 10 0x9162923191629231916292319162923191629231) = box23817_5_gram21_run0 :=
  box23817_5_gram21_run0_eq

private def box23817_5_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_5_gram21_run0 0 0 1 2 (74549508342302) false).map Grid.toRows)
private def box23817_5_gram21_left : Option (Grid 12) := box23817_5_gram21_leftRows.map Grid.ofRows
private theorem box23817_5_gram21_left_eq : splitChild? row23817Orientation.signs box23817_5_gram21_run0 0 0 1 2 (74549508342302) false = box23817_5_gram21_left := by decide +kernel

private def box23817_5_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_5_gram21_run0 0 0 1 2 (74549508342302) true).map Grid.toRows)
private def box23817_5_gram21_right : Option (Grid 12) := box23817_5_gram21_rightRows.map Grid.ofRows
private theorem box23817_5_gram21_right_eq : splitChild? row23817Orientation.signs box23817_5_gram21_run0 0 0 1 2 (74549508342302) true = box23817_5_gram21_right := by decide +kernel

private def box23817_5_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_5_gram21_left.bind (run row23817Orientation.signs 29 0x76a0a690a096a0769043432194a0a690a096a076a693a372a671a071426176216321a296635261526052a6714251923176217321502171203210))).map Grid.toRows)
private def box23817_5_gram22_run0 : Option (Grid 12) := box23817_5_gram22_run0Rows.map Grid.ofRows
private theorem box23817_5_gram22_run0_eq : (box23817_5_gram21_left.bind (run row23817Orientation.signs 29 0x76a0a690a096a0769043432194a0a690a096a076a693a372a671a071426176216321a296635261526052a6714251923176217321502171203210)) = box23817_5_gram22_run0 := by decide +kernel

private theorem box23817_5_gram22_run : box23817_5_gram21_left.bind (run row23817Orientation.signs 29 0x76a0a690a096a0769043432194a0a690a096a076a693a372a671a071426176216321a296635261526052a6714251923176217321502171203210) = box23817_5_gram22_run0 :=
  box23817_5_gram22_run0_eq

def box23817_5_gram22 : Tree 12 := .close 29 0x76a0a690a096a0769043432194a0a690a096a076a693a372a671a071426176216321a296635261526052a6714251923176217321502171203210
private theorem box23817_5_gram22_checked : box23817_5_gram22.checkToFrom row23817Orientation.signs (fun _ => false) box23817_5_gram21_left = true :=
  Tree.checkToFrom_close_eq box23817_5_gram22_run (by decide +kernel)

private def box23817_5_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_5_gram21_right.bind (run row23817Orientation.signs 23 0xa690a67076a9a096a076a693a372a6717621a396a29697536352615260527532a671762173215321502171203210))).map Grid.toRows)
private def box23817_5_gram23_run0 : Option (Grid 12) := box23817_5_gram23_run0Rows.map Grid.ofRows
private theorem box23817_5_gram23_run0_eq : (box23817_5_gram21_right.bind (run row23817Orientation.signs 23 0xa690a67076a9a096a076a693a372a6717621a396a29697536352615260527532a671762173215321502171203210)) = box23817_5_gram23_run0 := by decide +kernel

private theorem box23817_5_gram23_run : box23817_5_gram21_right.bind (run row23817Orientation.signs 23 0xa690a67076a9a096a076a693a372a6717621a396a29697536352615260527532a671762173215321502171203210) = box23817_5_gram23_run0 :=
  box23817_5_gram23_run0_eq

def box23817_5_gram23 : Tree 12 := .close 23 0xa690a67076a9a096a076a693a372a6717621a396a29697536352615260527532a671762173215321502171203210
private theorem box23817_5_gram23_checked : box23817_5_gram23.checkToFrom row23817Orientation.signs (fun _ => false) box23817_5_gram21_right = true :=
  Tree.checkToFrom_close_eq box23817_5_gram23_run (by decide +kernel)

def box23817_5_gram21 : Tree 12 := .split 10 0x9162923191629231916292319162923191629231 1 2 (74549508342302) box23817_5_gram22 box23817_5_gram23
private theorem box23817_5_gram21_checked : box23817_5_gram21.checkToFrom row23817Orientation.signs (fun _ => false) box23817_5_gram20_left = true :=
  Tree.checkToFrom_split_eq box23817_5_gram21_run box23817_5_gram21_left_eq box23817_5_gram21_right_eq box23817_5_gram22_checked box23817_5_gram23_checked

private def box23817_5_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_5_gram20_right.bind (run row23817Orientation.signs 7 0xb382916292319162827192317120))).map Grid.toRows)
private def box23817_5_gram24_run0 : Option (Grid 12) := box23817_5_gram24_run0Rows.map Grid.ofRows
private theorem box23817_5_gram24_run0_eq : (box23817_5_gram20_right.bind (run row23817Orientation.signs 7 0xb382916292319162827192317120)) = box23817_5_gram24_run0 := by decide +kernel

private theorem box23817_5_gram24_run : box23817_5_gram20_right.bind (run row23817Orientation.signs 7 0xb382916292319162827192317120) = box23817_5_gram24_run0 :=
  box23817_5_gram24_run0_eq

private def box23817_5_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_5_gram24_run0 0 0 1 2 (74549508342302) false).map Grid.toRows)
private def box23817_5_gram24_left : Option (Grid 12) := box23817_5_gram24_leftRows.map Grid.ofRows
private theorem box23817_5_gram24_left_eq : splitChild? row23817Orientation.signs box23817_5_gram24_run0 0 0 1 2 (74549508342302) false = box23817_5_gram24_left := by decide +kernel

private def box23817_5_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_5_gram24_run0 0 0 1 2 (74549508342302) true).map Grid.toRows)
private def box23817_5_gram24_right : Option (Grid 12) := box23817_5_gram24_rightRows.map Grid.ofRows
private theorem box23817_5_gram24_right_eq : splitChild? row23817Orientation.signs box23817_5_gram24_run0 0 0 1 2 (74549508342302) true = box23817_5_gram24_right := by decide +kernel

private def box23817_5_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_5_gram24_left.bind (run row23817Orientation.signs 32 0xb142b1324271b261426174a994a797a49753b3829562b13282717461923194b064b094a7b963b263b0639753b382916281328271746140619231b321632164b09760b263b063b382b182b1629162635261526052753281328271425192317621732163215321502171203210))).map Grid.toRows)
private def box23817_5_gram25_run0 : Option (Grid 12) := box23817_5_gram25_run0Rows.map Grid.ofRows
private theorem box23817_5_gram25_run0_eq : (box23817_5_gram24_left.bind (run row23817Orientation.signs 32 0xb142b1324271b261426174a994a797a49753b3829562b13282717461923194b064b094a7b963b263b0639753b382916281328271746140619231b321632164b09760b263b063b382b182b1629162635261526052753281328271425192317621732163215321502171203210)) = box23817_5_gram25_run0 := by decide +kernel

private def box23817_5_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_5_gram25_run0.bind (run row23817Orientation.signs 22 0xb142b1324271b261426174a994a797a49753b3829562b13282717461923194b064b094a7b963b263b0639753))).map Grid.toRows)
private def box23817_5_gram25_run32 : Option (Grid 12) := box23817_5_gram25_run32Rows.map Grid.ofRows
private theorem box23817_5_gram25_run32_eq : (box23817_5_gram25_run0.bind (run row23817Orientation.signs 22 0xb142b1324271b261426174a994a797a49753b3829562b13282717461923194b064b094a7b963b263b0639753)) = box23817_5_gram25_run32 := by decide +kernel

private theorem box23817_5_gram25_run : box23817_5_gram24_left.bind (run row23817Orientation.signs 54 0xb142b1324271b261426174a994a797a49753b3829562b13282717461923194b064b094a7b963b263b0639753b382916281328271746140619231b321632164b09760b263b063b382b182b1629162635261526052753281328271425192317621732163215321502171203210) = box23817_5_gram25_run32 :=
  run_from_eq row23817Orientation.signs 32 22 0xb142b1324271b261426174a994a797a49753b3829562b13282717461923194b064b094a7b963b263b0639753b382916281328271746140619231b321632164b09760b263b063b382b182b1629162635261526052753281328271425192317621732163215321502171203210 box23817_5_gram25_run0_eq (box23817_5_gram25_run32_eq)

def box23817_5_gram25 : Tree 12 := .close 54 0xb142b1324271b261426174a994a797a49753b3829562b13282717461923194b064b094a7b963b263b0639753b382916281328271746140619231b321632164b09760b263b063b382b182b1629162635261526052753281328271425192317621732163215321502171203210
private theorem box23817_5_gram25_checked : box23817_5_gram25.checkToFrom row23817Orientation.signs (fun _ => false) box23817_5_gram24_left = true :=
  Tree.checkToFrom_close_eq box23817_5_gram25_run (by decide +kernel)

private def box23817_5_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_5_gram24_right.bind (run row23817Orientation.signs 32 0x74a994a797a4975395627461923194b064b094a7b9639753b38291628271b261b0619231b3219162b13281328271b261745192317621b382b1629162b0626352615260527532b13281328271405173215321502171203210))).map Grid.toRows)
private def box23817_5_gram26_run0 : Option (Grid 12) := box23817_5_gram26_run0Rows.map Grid.ofRows
private theorem box23817_5_gram26_run0_eq : (box23817_5_gram24_right.bind (run row23817Orientation.signs 32 0x74a994a797a4975395627461923194b064b094a7b9639753b38291628271b261b0619231b3219162b13281328271b261745192317621b382b1629162b0626352615260527532b13281328271405173215321502171203210)) = box23817_5_gram26_run0 := by decide +kernel

private def box23817_5_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_5_gram26_run0.bind (run row23817Orientation.signs 12 0x74a994a797a4975395627461923194b064b094a7b9639753))).map Grid.toRows)
private def box23817_5_gram26_run32 : Option (Grid 12) := box23817_5_gram26_run32Rows.map Grid.ofRows
private theorem box23817_5_gram26_run32_eq : (box23817_5_gram26_run0.bind (run row23817Orientation.signs 12 0x74a994a797a4975395627461923194b064b094a7b9639753)) = box23817_5_gram26_run32 := by decide +kernel

private theorem box23817_5_gram26_run : box23817_5_gram24_right.bind (run row23817Orientation.signs 44 0x74a994a797a4975395627461923194b064b094a7b9639753b38291628271b261b0619231b3219162b13281328271b261745192317621b382b1629162b0626352615260527532b13281328271405173215321502171203210) = box23817_5_gram26_run32 :=
  run_from_eq row23817Orientation.signs 32 12 0x74a994a797a4975395627461923194b064b094a7b9639753b38291628271b261b0619231b3219162b13281328271b261745192317621b382b1629162b0626352615260527532b13281328271405173215321502171203210 box23817_5_gram26_run0_eq (box23817_5_gram26_run32_eq)

def box23817_5_gram26 : Tree 12 := .close 44 0x74a994a797a4975395627461923194b064b094a7b9639753b38291628271b261b0619231b3219162b13281328271b261745192317621b382b1629162b0626352615260527532b13281328271405173215321502171203210
private theorem box23817_5_gram26_checked : box23817_5_gram26.checkToFrom row23817Orientation.signs (fun _ => false) box23817_5_gram24_right = true :=
  Tree.checkToFrom_close_eq box23817_5_gram26_run (by decide +kernel)

def box23817_5_gram24 : Tree 12 := .split 7 0xb382916292319162827192317120 1 2 (74549508342302) box23817_5_gram25 box23817_5_gram26
private theorem box23817_5_gram24_checked : box23817_5_gram24.checkToFrom row23817Orientation.signs (fun _ => false) box23817_5_gram20_right = true :=
  Tree.checkToFrom_split_eq box23817_5_gram24_run box23817_5_gram24_left_eq box23817_5_gram24_right_eq box23817_5_gram25_checked box23817_5_gram26_checked

def box23817_5_gram20 : Tree 12 := .split 5 0x546191606152b3213210 0 7 (159271445791656) box23817_5_gram21 box23817_5_gram24
private theorem box23817_5_gram20_checked : box23817_5_gram20.checkToFrom row23817Orientation.signs (fun _ => false) box23817_5_gram18_right = true :=
  Tree.checkToFrom_split_eq box23817_5_gram20_run box23817_5_gram20_left_eq box23817_5_gram20_right_eq box23817_5_gram21_checked box23817_5_gram24_checked

def box23817_5_gram18 : Tree 12 := .split 0 0x0 1 2 (67724655268562) box23817_5_gram19 box23817_5_gram20
private theorem box23817_5_gram18_checked : box23817_5_gram18.checkToFrom row23817Orientation.signs (fun _ => false) box23817_5_gram12_right = true :=
  Tree.checkToFrom_split_eq box23817_5_gram18_run box23817_5_gram18_left_eq box23817_5_gram18_right_eq box23817_5_gram19_checked box23817_5_gram20_checked

def box23817_5_gram12 : Tree 12 := .split 2 0x60525021 0 7 (149924835233965) box23817_5_gram13 box23817_5_gram18
private theorem box23817_5_gram12_checked : box23817_5_gram12.checkToFrom row23817Orientation.signs (fun _ => false) box23817_5_gram11_left = true :=
  Tree.checkToFrom_split_eq box23817_5_gram12_run box23817_5_gram12_left_eq box23817_5_gram12_right_eq box23817_5_gram13_checked box23817_5_gram18_checked

private def box23817_5_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_5_gram11_right.bind (run row23817Orientation.signs 16 0x7132425121303210615221303210546142612130321061522130321021303210))).map Grid.toRows)
private def box23817_5_gram27_run0 : Option (Grid 12) := box23817_5_gram27_run0Rows.map Grid.ofRows
private theorem box23817_5_gram27_run0_eq : (box23817_5_gram11_right.bind (run row23817Orientation.signs 16 0x7132425121303210615221303210546142612130321061522130321021303210)) = box23817_5_gram27_run0 := by decide +kernel

private theorem box23817_5_gram27_run : box23817_5_gram11_right.bind (run row23817Orientation.signs 16 0x7132425121303210615221303210546142612130321061522130321021303210) = box23817_5_gram27_run0 :=
  box23817_5_gram27_run0_eq

private def box23817_5_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_5_gram27_run0 0 0 0 7 (149924835233965) false).map Grid.toRows)
private def box23817_5_gram27_left : Option (Grid 12) := box23817_5_gram27_leftRows.map Grid.ofRows
private theorem box23817_5_gram27_left_eq : splitChild? row23817Orientation.signs box23817_5_gram27_run0 0 0 0 7 (149924835233965) false = box23817_5_gram27_left := by decide +kernel

private def box23817_5_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_5_gram27_run0 0 0 0 7 (149924835233965) true).map Grid.toRows)
private def box23817_5_gram27_right : Option (Grid 12) := box23817_5_gram27_rightRows.map Grid.ofRows
private theorem box23817_5_gram27_right_eq : splitChild? row23817Orientation.signs box23817_5_gram27_run0 0 0 0 7 (149924835233965) true = box23817_5_gram27_right := by decide +kernel

private def box23817_5_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_5_gram27_left.bind (run row23817Orientation.signs 2 0x75327320))).map Grid.toRows)
private def box23817_5_gram28_run0 : Option (Grid 12) := box23817_5_gram28_run0Rows.map Grid.ofRows
private theorem box23817_5_gram28_run0_eq : (box23817_5_gram27_left.bind (run row23817Orientation.signs 2 0x75327320)) = box23817_5_gram28_run0 := by decide +kernel

private theorem box23817_5_gram28_run : box23817_5_gram27_left.bind (run row23817Orientation.signs 2 0x75327320) = box23817_5_gram28_run0 :=
  box23817_5_gram28_run0_eq

private def box23817_5_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_5_gram28_run0 0 0 1 2 (90999078986526) false).map Grid.toRows)
private def box23817_5_gram28_left : Option (Grid 12) := box23817_5_gram28_leftRows.map Grid.ofRows
private theorem box23817_5_gram28_left_eq : splitChild? row23817Orientation.signs box23817_5_gram28_run0 0 0 1 2 (90999078986526) false = box23817_5_gram28_left := by decide +kernel

private def box23817_5_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_5_gram28_run0 0 0 1 2 (90999078986526) true).map Grid.toRows)
private def box23817_5_gram28_right : Option (Grid 12) := box23817_5_gram28_rightRows.map Grid.ofRows
private theorem box23817_5_gram28_right_eq : splitChild? row23817Orientation.signs box23817_5_gram28_run0 0 0 1 2 (90999078986526) true = box23817_5_gram28_right := by decide +kernel

private def box23817_5_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_5_gram28_left.bind (run row23817Orientation.signs 14 0x7163637273627162637176a997537532a67176217321532171203210))).map Grid.toRows)
private def box23817_5_gram29_run0 : Option (Grid 12) := box23817_5_gram29_run0Rows.map Grid.ofRows
private theorem box23817_5_gram29_run0_eq : (box23817_5_gram28_left.bind (run row23817Orientation.signs 14 0x7163637273627162637176a997537532a67176217321532171203210)) = box23817_5_gram29_run0 := by decide +kernel

private theorem box23817_5_gram29_run : box23817_5_gram28_left.bind (run row23817Orientation.signs 14 0x7163637273627162637176a997537532a67176217321532171203210) = box23817_5_gram29_run0 :=
  box23817_5_gram29_run0_eq

def box23817_5_gram29 : Tree 12 := .close 14 0x7163637273627162637176a997537532a67176217321532171203210
private theorem box23817_5_gram29_checked : box23817_5_gram29.checkToFrom row23817Orientation.signs (fun _ => false) box23817_5_gram28_left = true :=
  Tree.checkToFrom_close_eq box23817_5_gram29_run (by decide +kernel)

private def box23817_5_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_5_gram28_right.bind (run row23817Orientation.signs 22 0x437074a994a77385975394537532743243714261745142514051853154217321532143215021213071203210))).map Grid.toRows)
private def box23817_5_gram30_run0 : Option (Grid 12) := box23817_5_gram30_run0Rows.map Grid.ofRows
private theorem box23817_5_gram30_run0_eq : (box23817_5_gram28_right.bind (run row23817Orientation.signs 22 0x437074a994a77385975394537532743243714261745142514051853154217321532143215021213071203210)) = box23817_5_gram30_run0 := by decide +kernel

private theorem box23817_5_gram30_run : box23817_5_gram28_right.bind (run row23817Orientation.signs 22 0x437074a994a77385975394537532743243714261745142514051853154217321532143215021213071203210) = box23817_5_gram30_run0 :=
  box23817_5_gram30_run0_eq

def box23817_5_gram30 : Tree 12 := .close 22 0x437074a994a77385975394537532743243714261745142514051853154217321532143215021213071203210
private theorem box23817_5_gram30_checked : box23817_5_gram30.checkToFrom row23817Orientation.signs (fun _ => false) box23817_5_gram28_right = true :=
  Tree.checkToFrom_close_eq box23817_5_gram30_run (by decide +kernel)

def box23817_5_gram28 : Tree 12 := .split 2 0x75327320 1 2 (90999078986526) box23817_5_gram29 box23817_5_gram30
private theorem box23817_5_gram28_checked : box23817_5_gram28.checkToFrom row23817Orientation.signs (fun _ => false) box23817_5_gram27_left = true :=
  Tree.checkToFrom_split_eq box23817_5_gram28_run box23817_5_gram28_left_eq box23817_5_gram28_right_eq box23817_5_gram29_checked box23817_5_gram30_checked

private def box23817_5_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_5_gram27_right.bind (run row23817Orientation.signs 3 0x753273217120))).map Grid.toRows)
private def box23817_5_gram31_run0 : Option (Grid 12) := box23817_5_gram31_run0Rows.map Grid.ofRows
private theorem box23817_5_gram31_run0_eq : (box23817_5_gram27_right.bind (run row23817Orientation.signs 3 0x753273217120)) = box23817_5_gram31_run0 := by decide +kernel

private theorem box23817_5_gram31_run : box23817_5_gram27_right.bind (run row23817Orientation.signs 3 0x753273217120) = box23817_5_gram31_run0 :=
  box23817_5_gram31_run0_eq

private def box23817_5_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_5_gram31_run0 0 0 1 2 (90999078986526) false).map Grid.toRows)
private def box23817_5_gram31_left : Option (Grid 12) := box23817_5_gram31_leftRows.map Grid.ofRows
private theorem box23817_5_gram31_left_eq : splitChild? row23817Orientation.signs box23817_5_gram31_run0 0 0 1 2 (90999078986526) false = box23817_5_gram31_left := by decide +kernel

private def box23817_5_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_5_gram31_run0 0 0 1 2 (90999078986526) true).map Grid.toRows)
private def box23817_5_gram31_right : Option (Grid 12) := box23817_5_gram31_rightRows.map Grid.ofRows
private theorem box23817_5_gram31_right_eq : splitChild? row23817Orientation.signs box23817_5_gram31_run0 0 0 1 2 (90999078986526) true = box23817_5_gram31_right := by decide +kernel

private def box23817_5_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_5_gram31_left.bind (run row23817Orientation.signs 32 0x9162813282718061a6419231a176a64186214321a176b7654261a641762164b091609163b362b162b062635261526052b34242514051542173215321502171203210))).map Grid.toRows)
private def box23817_5_gram32_run0 : Option (Grid 12) := box23817_5_gram32_run0Rows.map Grid.ofRows
private theorem box23817_5_gram32_run0_eq : (box23817_5_gram31_left.bind (run row23817Orientation.signs 32 0x9162813282718061a6419231a176a64186214321a176b7654261a641762164b091609163b362b162b062635261526052b34242514051542173215321502171203210)) = box23817_5_gram32_run0 := by decide +kernel

private def box23817_5_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_5_gram32_run0.bind (run row23817Orientation.signs 1 0x9162))).map Grid.toRows)
private def box23817_5_gram32_run32 : Option (Grid 12) := box23817_5_gram32_run32Rows.map Grid.ofRows
private theorem box23817_5_gram32_run32_eq : (box23817_5_gram32_run0.bind (run row23817Orientation.signs 1 0x9162)) = box23817_5_gram32_run32 := by decide +kernel

private theorem box23817_5_gram32_run : box23817_5_gram31_left.bind (run row23817Orientation.signs 33 0x9162813282718061a6419231a176a64186214321a176b7654261a641762164b091609163b362b162b062635261526052b34242514051542173215321502171203210) = box23817_5_gram32_run32 :=
  run_from_eq row23817Orientation.signs 32 1 0x9162813282718061a6419231a176a64186214321a176b7654261a641762164b091609163b362b162b062635261526052b34242514051542173215321502171203210 box23817_5_gram32_run0_eq (box23817_5_gram32_run32_eq)

private def box23817_5_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_5_gram32_run32 0 0 0 7 (159271445791656) false).map Grid.toRows)
private def box23817_5_gram32_left : Option (Grid 12) := box23817_5_gram32_leftRows.map Grid.ofRows
private theorem box23817_5_gram32_left_eq : splitChild? row23817Orientation.signs box23817_5_gram32_run32 0 0 0 7 (159271445791656) false = box23817_5_gram32_left := by decide +kernel

private def box23817_5_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_5_gram32_run32 0 0 0 7 (159271445791656) true).map Grid.toRows)
private def box23817_5_gram32_right : Option (Grid 12) := box23817_5_gram32_rightRows.map Grid.ofRows
private theorem box23817_5_gram32_right_eq : splitChild? row23817Orientation.signs box23817_5_gram32_run32 0 0 0 7 (159271445791656) true = box23817_5_gram32_right := by decide +kernel

private def box23817_5_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_5_gram32_left.bind (run row23817Orientation.signs 20 0x43a7a396a375a693a593a372a6717451a54176a9a396a296a17697537532a6719231762173217120))).map Grid.toRows)
private def box23817_5_gram33_run0 : Option (Grid 12) := box23817_5_gram33_run0Rows.map Grid.ofRows
private theorem box23817_5_gram33_run0_eq : (box23817_5_gram32_left.bind (run row23817Orientation.signs 20 0x43a7a396a375a693a593a372a6717451a54176a9a396a296a17697537532a6719231762173217120)) = box23817_5_gram33_run0 := by decide +kernel

private theorem box23817_5_gram33_run : box23817_5_gram32_left.bind (run row23817Orientation.signs 20 0x43a7a396a375a693a593a372a6717451a54176a9a396a296a17697537532a6719231762173217120) = box23817_5_gram33_run0 :=
  box23817_5_gram33_run0_eq

def box23817_5_gram33 : Tree 12 := .close 20 0x43a7a396a375a693a593a372a6717451a54176a9a396a296a17697537532a6719231762173217120
private theorem box23817_5_gram33_checked : box23817_5_gram33.checkToFrom row23817Orientation.signs (fun _ => false) box23817_5_gram32_left = true :=
  Tree.checkToFrom_close_eq box23817_5_gram33_run (by decide +kernel)

private def box23817_5_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_5_gram32_right.bind (run row23817Orientation.signs 32 0xb094b083b963904343b2b382b34282714361b2614261406164b0b9a094a064a0a6909460ba40b098b187a076b9639863b382b732813286718271b261a061806164b0a690b098a176a076b083b9639863b382b182813286718271a071762173207120))).map Grid.toRows)
private def box23817_5_gram34_run0 : Option (Grid 12) := box23817_5_gram34_run0Rows.map Grid.ofRows
private theorem box23817_5_gram34_run0_eq : (box23817_5_gram32_right.bind (run row23817Orientation.signs 32 0xb094b083b963904343b2b382b34282714361b2614261406164b0b9a094a064a0a6909460ba40b098b187a076b9639863b382b732813286718271b261a061806164b0a690b098a176a076b083b9639863b382b182813286718271a071762173207120)) = box23817_5_gram34_run0 := by decide +kernel

private def box23817_5_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_5_gram34_run0.bind (run row23817Orientation.signs 17 0xb094b083b963904343b2b382b34282714361b2614261406164b0b9a094a064a0a690))).map Grid.toRows)
private def box23817_5_gram34_run32 : Option (Grid 12) := box23817_5_gram34_run32Rows.map Grid.ofRows
private theorem box23817_5_gram34_run32_eq : (box23817_5_gram34_run0.bind (run row23817Orientation.signs 17 0xb094b083b963904343b2b382b34282714361b2614261406164b0b9a094a064a0a690)) = box23817_5_gram34_run32 := by decide +kernel

private theorem box23817_5_gram34_run : box23817_5_gram32_right.bind (run row23817Orientation.signs 49 0xb094b083b963904343b2b382b34282714361b2614261406164b0b9a094a064a0a6909460ba40b098b187a076b9639863b382b732813286718271b261a061806164b0a690b098a176a076b083b9639863b382b182813286718271a071762173207120) = box23817_5_gram34_run32 :=
  run_from_eq row23817Orientation.signs 32 17 0xb094b083b963904343b2b382b34282714361b2614261406164b0b9a094a064a0a6909460ba40b098b187a076b9639863b382b732813286718271b261a061806164b0a690b098a176a076b083b9639863b382b182813286718271a071762173207120 box23817_5_gram34_run0_eq (box23817_5_gram34_run32_eq)

def box23817_5_gram34 : Tree 12 := .close 49 0xb094b083b963904343b2b382b34282714361b2614261406164b0b9a094a064a0a6909460ba40b098b187a076b9639863b382b732813286718271b261a061806164b0a690b098a176a076b083b9639863b382b182813286718271a071762173207120
private theorem box23817_5_gram34_checked : box23817_5_gram34.checkToFrom row23817Orientation.signs (fun _ => false) box23817_5_gram32_right = true :=
  Tree.checkToFrom_close_eq box23817_5_gram34_run (by decide +kernel)

def box23817_5_gram32 : Tree 12 := .split 33 0x9162813282718061a6419231a176a64186214321a176b7654261a641762164b091609163b362b162b062635261526052b34242514051542173215321502171203210 0 7 (159271445791656) box23817_5_gram33 box23817_5_gram34
private theorem box23817_5_gram32_checked : box23817_5_gram32.checkToFrom row23817Orientation.signs (fun _ => false) box23817_5_gram31_left = true :=
  Tree.checkToFrom_split_eq box23817_5_gram32_run box23817_5_gram32_left_eq box23817_5_gram32_right_eq box23817_5_gram33_checked box23817_5_gram34_checked

private def box23817_5_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_5_gram31_right.bind (run row23817Orientation.signs 32 0x739697a46352746176217321532194b064b0b96021307120321094a7b0839753b382b362b062635261526052b34275327132803282717451405182315421732153215021213071203210))).map Grid.toRows)
private def box23817_5_gram35_run0 : Option (Grid 12) := box23817_5_gram35_run0Rows.map Grid.ofRows
private theorem box23817_5_gram35_run0_eq : (box23817_5_gram31_right.bind (run row23817Orientation.signs 32 0x739697a46352746176217321532194b064b0b96021307120321094a7b0839753b382b362b062635261526052b34275327132803282717451405182315421732153215021213071203210)) = box23817_5_gram35_run0 := by decide +kernel

private def box23817_5_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_5_gram35_run0.bind (run row23817Orientation.signs 5 0x739697a4635274617621))).map Grid.toRows)
private def box23817_5_gram35_run32 : Option (Grid 12) := box23817_5_gram35_run32Rows.map Grid.ofRows
private theorem box23817_5_gram35_run32_eq : (box23817_5_gram35_run0.bind (run row23817Orientation.signs 5 0x739697a4635274617621)) = box23817_5_gram35_run32 := by decide +kernel

private theorem box23817_5_gram35_run : box23817_5_gram31_right.bind (run row23817Orientation.signs 37 0x739697a46352746176217321532194b064b0b96021307120321094a7b0839753b382b362b062635261526052b34275327132803282717451405182315421732153215021213071203210) = box23817_5_gram35_run32 :=
  run_from_eq row23817Orientation.signs 32 5 0x739697a46352746176217321532194b064b0b96021307120321094a7b0839753b382b362b062635261526052b34275327132803282717451405182315421732153215021213071203210 box23817_5_gram35_run0_eq (box23817_5_gram35_run32_eq)

def box23817_5_gram35 : Tree 12 := .close 37 0x739697a46352746176217321532194b064b0b96021307120321094a7b0839753b382b362b062635261526052b34275327132803282717451405182315421732153215021213071203210
private theorem box23817_5_gram35_checked : box23817_5_gram35.checkToFrom row23817Orientation.signs (fun _ => false) box23817_5_gram31_right = true :=
  Tree.checkToFrom_close_eq box23817_5_gram35_run (by decide +kernel)

def box23817_5_gram31 : Tree 12 := .split 3 0x753273217120 1 2 (90999078986526) box23817_5_gram32 box23817_5_gram35
private theorem box23817_5_gram31_checked : box23817_5_gram31.checkToFrom row23817Orientation.signs (fun _ => false) box23817_5_gram27_right = true :=
  Tree.checkToFrom_split_eq box23817_5_gram31_run box23817_5_gram31_left_eq box23817_5_gram31_right_eq box23817_5_gram32_checked box23817_5_gram35_checked

def box23817_5_gram27 : Tree 12 := .split 16 0x7132425121303210615221303210546142612130321061522130321021303210 0 7 (149924835233965) box23817_5_gram28 box23817_5_gram31
private theorem box23817_5_gram27_checked : box23817_5_gram27.checkToFrom row23817Orientation.signs (fun _ => false) box23817_5_gram11_right = true :=
  Tree.checkToFrom_split_eq box23817_5_gram27_run box23817_5_gram27_left_eq box23817_5_gram27_right_eq box23817_5_gram28_checked box23817_5_gram31_checked

def box23817_5_gram11 : Tree 12 := .split 0 0x0 1 2 (81374361416043) box23817_5_gram12 box23817_5_gram27
theorem box23817_5_gram11_checked : box23817_5_gram11.checkToFrom row23817Orientation.signs (fun _ => false) box23817_5_gram10_left = true :=
  Tree.checkToFrom_split_eq box23817_5_gram11_run box23817_5_gram11_left_eq box23817_5_gram11_right_eq box23817_5_gram12_checked box23817_5_gram27_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
