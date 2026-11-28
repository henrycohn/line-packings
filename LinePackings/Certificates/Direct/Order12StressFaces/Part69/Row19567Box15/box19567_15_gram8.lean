module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part69.Row19567Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part69.Row19567Box15.Bounds

/-! # Gram checks for row 19567 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19567_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_15_gram0_right.bind (run row19567Orientation.signs 21 0x502121303210215321303210215321303210215321303210215321303210215321303210215321303210))).map Grid.toRows)
private def box19567_15_gram8_run0 : Option (Grid 12) := box19567_15_gram8_run0Rows.map Grid.ofRows
private theorem box19567_15_gram8_run0_eq : (box19567_15_gram0_right.bind (run row19567Orientation.signs 21 0x502121303210215321303210215321303210215321303210215321303210215321303210215321303210)) = box19567_15_gram8_run0 := by decide +kernel

private theorem box19567_15_gram8_run : box19567_15_gram0_right.bind (run row19567Orientation.signs 21 0x502121303210215321303210215321303210215321303210215321303210215321303210215321303210) = box19567_15_gram8_run0 :=
  box19567_15_gram8_run0_eq

private def box19567_15_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_15_gram8_run0 0 0 3 4 (117282897398217) false).map Grid.toRows)
private def box19567_15_gram8_left : Option (Grid 12) := box19567_15_gram8_leftRows.map Grid.ofRows
private theorem box19567_15_gram8_left_eq : splitChild? row19567Orientation.signs box19567_15_gram8_run0 0 0 3 4 (117282897398217) false = box19567_15_gram8_left := by decide +kernel

private def box19567_15_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_15_gram8_run0 0 0 3 4 (117282897398217) true).map Grid.toRows)
private def box19567_15_gram8_right : Option (Grid 12) := box19567_15_gram8_rightRows.map Grid.ofRows
private theorem box19567_15_gram8_right_eq : splitChild? row19567Orientation.signs box19567_15_gram8_run0 0 0 3 4 (117282897398217) true = box19567_15_gram8_right := by decide +kernel

private theorem box19567_15_gram9_run : box19567_15_gram8_left.bind (run row19567Orientation.signs 0 0x0) = box19567_15_gram8_left :=
  run_from_zero row19567Orientation.signs 0 box19567_15_gram8_left

private def box19567_15_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_15_gram8_left 0 0 3 9 (164743236225479) false).map Grid.toRows)
private def box19567_15_gram9_left : Option (Grid 12) := box19567_15_gram9_leftRows.map Grid.ofRows
private theorem box19567_15_gram9_left_eq : splitChild? row19567Orientation.signs box19567_15_gram8_left 0 0 3 9 (164743236225479) false = box19567_15_gram9_left := by decide +kernel

private def box19567_15_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_15_gram8_left 0 0 3 9 (164743236225479) true).map Grid.toRows)
private def box19567_15_gram9_right : Option (Grid 12) := box19567_15_gram9_rightRows.map Grid.ofRows
private theorem box19567_15_gram9_right_eq : splitChild? row19567Orientation.signs box19567_15_gram8_left 0 0 3 9 (164743236225479) true = box19567_15_gram9_right := by decide +kernel

private def box19567_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_15_gram9_left.bind (run row19567Orientation.signs 1 0x9031))).map Grid.toRows)
private def box19567_15_gram10_run0 : Option (Grid 12) := box19567_15_gram10_run0Rows.map Grid.ofRows
private theorem box19567_15_gram10_run0_eq : (box19567_15_gram9_left.bind (run row19567Orientation.signs 1 0x9031)) = box19567_15_gram10_run0 := by decide +kernel

private theorem box19567_15_gram10_run : box19567_15_gram9_left.bind (run row19567Orientation.signs 1 0x9031) = box19567_15_gram10_run0 :=
  box19567_15_gram10_run0_eq

private def box19567_15_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_15_gram10_run0 0 0 3 4 (75518390487554) false).map Grid.toRows)
private def box19567_15_gram10_left : Option (Grid 12) := box19567_15_gram10_leftRows.map Grid.ofRows
private theorem box19567_15_gram10_left_eq : splitChild? row19567Orientation.signs box19567_15_gram10_run0 0 0 3 4 (75518390487554) false = box19567_15_gram10_left := by decide +kernel

private def box19567_15_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_15_gram10_run0 0 0 3 4 (75518390487554) true).map Grid.toRows)
private def box19567_15_gram10_right : Option (Grid 12) := box19567_15_gram10_rightRows.map Grid.ofRows
private theorem box19567_15_gram10_right_eq : splitChild? row19567Orientation.signs box19567_15_gram10_run0 0 0 3 4 (75518390487554) true = box19567_15_gram10_right := by decide +kernel

private def box19567_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_15_gram10_left.bind (run row19567Orientation.signs 6 0xa041a294a194924391435431))).map Grid.toRows)
private def box19567_15_gram11_run0 : Option (Grid 12) := box19567_15_gram11_run0Rows.map Grid.ofRows
private theorem box19567_15_gram11_run0_eq : (box19567_15_gram10_left.bind (run row19567Orientation.signs 6 0xa041a294a194924391435431)) = box19567_15_gram11_run0 := by decide +kernel

private theorem box19567_15_gram11_run : box19567_15_gram10_left.bind (run row19567Orientation.signs 6 0xa041a294a194924391435431) = box19567_15_gram11_run0 :=
  box19567_15_gram11_run0_eq

private def box19567_15_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_15_gram11_run0 0 0 3 9 (142265425513499) false).map Grid.toRows)
private def box19567_15_gram11_left : Option (Grid 12) := box19567_15_gram11_leftRows.map Grid.ofRows
private theorem box19567_15_gram11_left_eq : splitChild? row19567Orientation.signs box19567_15_gram11_run0 0 0 3 9 (142265425513499) false = box19567_15_gram11_left := by decide +kernel

private def box19567_15_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_15_gram11_run0 0 0 3 9 (142265425513499) true).map Grid.toRows)
private def box19567_15_gram11_right : Option (Grid 12) := box19567_15_gram11_rightRows.map Grid.ofRows
private theorem box19567_15_gram11_right_eq : splitChild? row19567Orientation.signs box19567_15_gram11_run0 0 0 3 9 (142265425513499) true = box19567_15_gram11_right := by decide +kernel

private def box19567_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_15_gram11_left.bind (run row19567Orientation.signs 32 0xa09790a4976470a3a073743070a9a398a0949764a8739043a04297324051a3985496726370639562653276a1a89076a4a09497837483a8739243904380436052a042405150313210549687b321539562653274a15361b3a7a296a894a3946394a194a0948493924391439043))).map Grid.toRows)
private def box19567_15_gram12_run0 : Option (Grid 12) := box19567_15_gram12_run0Rows.map Grid.ofRows
private theorem box19567_15_gram12_run0_eq : (box19567_15_gram11_left.bind (run row19567Orientation.signs 32 0xa09790a4976470a3a073743070a9a398a0949764a8739043a04297324051a3985496726370639562653276a1a89076a4a09497837483a8739243904380436052a042405150313210549687b321539562653274a15361b3a7a296a894a3946394a194a0948493924391439043)) = box19567_15_gram12_run0 := by decide +kernel

private def box19567_15_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_15_gram12_run0.bind (run row19567Orientation.signs 22 0xa09790a4976470a3a073743070a9a398a0949764a8739043a04297324051a3985496726370639562653276a1))).map Grid.toRows)
private def box19567_15_gram12_run32 : Option (Grid 12) := box19567_15_gram12_run32Rows.map Grid.ofRows
private theorem box19567_15_gram12_run32_eq : (box19567_15_gram12_run0.bind (run row19567Orientation.signs 22 0xa09790a4976470a3a073743070a9a398a0949764a8739043a04297324051a3985496726370639562653276a1)) = box19567_15_gram12_run32 := by decide +kernel

private theorem box19567_15_gram12_run : box19567_15_gram11_left.bind (run row19567Orientation.signs 54 0xa09790a4976470a3a073743070a9a398a0949764a8739043a04297324051a3985496726370639562653276a1a89076a4a09497837483a8739243904380436052a042405150313210549687b321539562653274a15361b3a7a296a894a3946394a194a0948493924391439043) = box19567_15_gram12_run32 :=
  run_from_eq row19567Orientation.signs 32 22 0xa09790a4976470a3a073743070a9a398a0949764a8739043a04297324051a3985496726370639562653276a1a89076a4a09497837483a8739243904380436052a042405150313210549687b321539562653274a15361b3a7a296a894a3946394a194a0948493924391439043 box19567_15_gram12_run0_eq (box19567_15_gram12_run32_eq)

def box19567_15_gram12 : Tree 12 := .close 54 0xa09790a4976470a3a073743070a9a398a0949764a8739043a04297324051a3985496726370639562653276a1a89076a4a09497837483a8739243904380436052a042405150313210549687b321539562653274a15361b3a7a296a894a3946394a194a0948493924391439043
private theorem box19567_15_gram12_checked : box19567_15_gram12.checkToFrom row19567Orientation.signs (fun _ => false) box19567_15_gram11_left = true :=
  Tree.checkToFrom_close_eq box19567_15_gram12_run (by decide +kernel)

private def box19567_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_15_gram11_right.bind (run row19567Orientation.signs 22 0x41a991a7a19791a4978397a18761a19797649783748376a176a487b374a1b3a78694a394a194849381939143))).map Grid.toRows)
private def box19567_15_gram13_run0 : Option (Grid 12) := box19567_15_gram13_run0Rows.map Grid.ofRows
private theorem box19567_15_gram13_run0_eq : (box19567_15_gram11_right.bind (run row19567Orientation.signs 22 0x41a991a7a19791a4978397a18761a19797649783748376a176a487b374a1b3a78694a394a194849381939143)) = box19567_15_gram13_run0 := by decide +kernel

private theorem box19567_15_gram13_run : box19567_15_gram11_right.bind (run row19567Orientation.signs 22 0x41a991a7a19791a4978397a18761a19797649783748376a176a487b374a1b3a78694a394a194849381939143) = box19567_15_gram13_run0 :=
  box19567_15_gram13_run0_eq

def box19567_15_gram13 : Tree 12 := .close 22 0x41a991a7a19791a4978397a18761a19797649783748376a176a487b374a1b3a78694a394a194849381939143
private theorem box19567_15_gram13_checked : box19567_15_gram13.checkToFrom row19567Orientation.signs (fun _ => false) box19567_15_gram11_right = true :=
  Tree.checkToFrom_close_eq box19567_15_gram13_run (by decide +kernel)

def box19567_15_gram11 : Tree 12 := .split 6 0xa041a294a194924391435431 3 9 (142265425513499) box19567_15_gram12 box19567_15_gram13
private theorem box19567_15_gram11_checked : box19567_15_gram11.checkToFrom row19567Orientation.signs (fun _ => false) box19567_15_gram10_left = true :=
  Tree.checkToFrom_split_eq box19567_15_gram11_run box19567_15_gram11_left_eq box19567_15_gram11_right_eq box19567_15_gram12_checked box19567_15_gram13_checked

private def box19567_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_15_gram10_right.bind (run row19567Orientation.signs 5 0x65326394a2949243a041))).map Grid.toRows)
private def box19567_15_gram14_run0 : Option (Grid 12) := box19567_15_gram14_run0Rows.map Grid.ofRows
private theorem box19567_15_gram14_run0_eq : (box19567_15_gram10_right.bind (run row19567Orientation.signs 5 0x65326394a2949243a041)) = box19567_15_gram14_run0 := by decide +kernel

private theorem box19567_15_gram14_run : box19567_15_gram10_right.bind (run row19567Orientation.signs 5 0x65326394a2949243a041) = box19567_15_gram14_run0 :=
  box19567_15_gram14_run0_eq

private def box19567_15_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_15_gram14_run0 0 0 3 9 (142265425513499) false).map Grid.toRows)
private def box19567_15_gram14_left : Option (Grid 12) := box19567_15_gram14_leftRows.map Grid.ofRows
private theorem box19567_15_gram14_left_eq : splitChild? row19567Orientation.signs box19567_15_gram14_run0 0 0 3 9 (142265425513499) false = box19567_15_gram14_left := by decide +kernel

private def box19567_15_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_15_gram14_run0 0 0 3 9 (142265425513499) true).map Grid.toRows)
private def box19567_15_gram14_right : Option (Grid 12) := box19567_15_gram14_rightRows.map Grid.ofRows
private theorem box19567_15_gram14_right_eq : splitChild? row19567Orientation.signs box19567_15_gram14_run0 0 0 3 9 (142265425513499) true = box19567_15_gram14_right := by decide +kernel

private def box19567_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_15_gram14_left.bind (run row19567Orientation.signs 6 0x605250315361a89463948493))).map Grid.toRows)
private def box19567_15_gram15_run0 : Option (Grid 12) := box19567_15_gram15_run0Rows.map Grid.ofRows
private theorem box19567_15_gram15_run0_eq : (box19567_15_gram14_left.bind (run row19567Orientation.signs 6 0x605250315361a89463948493)) = box19567_15_gram15_run0 := by decide +kernel

private theorem box19567_15_gram15_run : box19567_15_gram14_left.bind (run row19567Orientation.signs 6 0x605250315361a89463948493) = box19567_15_gram15_run0 :=
  box19567_15_gram15_run0_eq

private def box19567_15_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_15_gram15_run0 0 0 3 4 (96400643942885) false).map Grid.toRows)
private def box19567_15_gram15_left : Option (Grid 12) := box19567_15_gram15_leftRows.map Grid.ofRows
private theorem box19567_15_gram15_left_eq : splitChild? row19567Orientation.signs box19567_15_gram15_run0 0 0 3 4 (96400643942885) false = box19567_15_gram15_left := by decide +kernel

private def box19567_15_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_15_gram15_run0 0 0 3 4 (96400643942885) true).map Grid.toRows)
private def box19567_15_gram15_right : Option (Grid 12) := box19567_15_gram15_rightRows.map Grid.ofRows
private theorem box19567_15_gram15_right_eq : splitChild? row19567Orientation.signs box19567_15_gram15_run0 0 0 3 4 (96400643942885) true = box19567_15_gram15_right := by decide +kernel

private def box19567_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_15_gram15_left.bind (run row19567Orientation.signs 27 0xa09790a4a084976476a370a397837483a873975387539543854380439562536254325361a89084903240a3946394a094849390434031))).map Grid.toRows)
private def box19567_15_gram16_run0 : Option (Grid 12) := box19567_15_gram16_run0Rows.map Grid.ofRows
private theorem box19567_15_gram16_run0_eq : (box19567_15_gram15_left.bind (run row19567Orientation.signs 27 0xa09790a4a084976476a370a397837483a873975387539543854380439562536254325361a89084903240a3946394a094849390434031)) = box19567_15_gram16_run0 := by decide +kernel

private theorem box19567_15_gram16_run : box19567_15_gram15_left.bind (run row19567Orientation.signs 27 0xa09790a4a084976476a370a397837483a873975387539543854380439562536254325361a89084903240a3946394a094849390434031) = box19567_15_gram16_run0 :=
  box19567_15_gram16_run0_eq

def box19567_15_gram16 : Tree 12 := .close 27 0xa09790a4a084976476a370a397837483a873975387539543854380439562536254325361a89084903240a3946394a094849390434031
private theorem box19567_15_gram16_checked : box19567_15_gram16.checkToFrom row19567Orientation.signs (fun _ => false) box19567_15_gram15_left = true :=
  Tree.checkToFrom_close_eq box19567_15_gram16_run (by decide +kernel)

private def box19567_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_15_gram15_right.bind (run row19567Orientation.signs 23 0xa098a87387538543804353629062a04253618490a84092403240a296a3946394a094609484939243904354314031))).map Grid.toRows)
private def box19567_15_gram17_run0 : Option (Grid 12) := box19567_15_gram17_run0Rows.map Grid.ofRows
private theorem box19567_15_gram17_run0_eq : (box19567_15_gram15_right.bind (run row19567Orientation.signs 23 0xa098a87387538543804353629062a04253618490a84092403240a296a3946394a094609484939243904354314031)) = box19567_15_gram17_run0 := by decide +kernel

private theorem box19567_15_gram17_run : box19567_15_gram15_right.bind (run row19567Orientation.signs 23 0xa098a87387538543804353629062a04253618490a84092403240a296a3946394a094609484939243904354314031) = box19567_15_gram17_run0 :=
  box19567_15_gram17_run0_eq

def box19567_15_gram17 : Tree 12 := .close 23 0xa098a87387538543804353629062a04253618490a84092403240a296a3946394a094609484939243904354314031
private theorem box19567_15_gram17_checked : box19567_15_gram17.checkToFrom row19567Orientation.signs (fun _ => false) box19567_15_gram15_right = true :=
  Tree.checkToFrom_close_eq box19567_15_gram17_run (by decide +kernel)

def box19567_15_gram15 : Tree 12 := .split 6 0x605250315361a89463948493 3 4 (96400643942885) box19567_15_gram16 box19567_15_gram17
private theorem box19567_15_gram15_checked : box19567_15_gram15.checkToFrom row19567Orientation.signs (fun _ => false) box19567_15_gram14_left = true :=
  Tree.checkToFrom_split_eq box19567_15_gram15_run box19567_15_gram15_left_eq box19567_15_gram15_right_eq box19567_15_gram16_checked box19567_15_gram17_checked

private def box19567_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_15_gram14_right.bind (run row19567Orientation.signs 2 0xa8948493))).map Grid.toRows)
private def box19567_15_gram18_run0 : Option (Grid 12) := box19567_15_gram18_run0Rows.map Grid.ofRows
private theorem box19567_15_gram18_run0_eq : (box19567_15_gram14_right.bind (run row19567Orientation.signs 2 0xa8948493)) = box19567_15_gram18_run0 := by decide +kernel

private theorem box19567_15_gram18_run : box19567_15_gram14_right.bind (run row19567Orientation.signs 2 0xa8948493) = box19567_15_gram18_run0 :=
  box19567_15_gram18_run0_eq

private def box19567_15_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_15_gram18_run0 0 0 3 4 (96400643942885) false).map Grid.toRows)
private def box19567_15_gram18_left : Option (Grid 12) := box19567_15_gram18_leftRows.map Grid.ofRows
private theorem box19567_15_gram18_left_eq : splitChild? row19567Orientation.signs box19567_15_gram18_run0 0 0 3 4 (96400643942885) false = box19567_15_gram18_left := by decide +kernel

private def box19567_15_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_15_gram18_run0 0 0 3 4 (96400643942885) true).map Grid.toRows)
private def box19567_15_gram18_right : Option (Grid 12) := box19567_15_gram18_rightRows.map Grid.ofRows
private theorem box19567_15_gram18_right_eq : splitChild? row19567Orientation.signs box19567_15_gram18_run0 0 0 3 4 (96400643942885) true = box19567_15_gram18_right := by decide +kernel

private def box19567_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_15_gram18_left.bind (run row19567Orientation.signs 18 0x90a8a098a87387538543536254325361a89084903240a3946394a0949043804354314031))).map Grid.toRows)
private def box19567_15_gram19_run0 : Option (Grid 12) := box19567_15_gram19_run0Rows.map Grid.ofRows
private theorem box19567_15_gram19_run0_eq : (box19567_15_gram18_left.bind (run row19567Orientation.signs 18 0x90a8a098a87387538543536254325361a89084903240a3946394a0949043804354314031)) = box19567_15_gram19_run0 := by decide +kernel

private theorem box19567_15_gram19_run : box19567_15_gram18_left.bind (run row19567Orientation.signs 18 0x90a8a098a87387538543536254325361a89084903240a3946394a0949043804354314031) = box19567_15_gram19_run0 :=
  box19567_15_gram19_run0_eq

def box19567_15_gram19 : Tree 12 := .close 18 0x90a8a098a87387538543536254325361a89084903240a3946394a0949043804354314031
private theorem box19567_15_gram19_checked : box19567_15_gram19.checkToFrom row19567Orientation.signs (fun _ => false) box19567_15_gram18_left = true :=
  Tree.checkToFrom_close_eq box19567_15_gram19_run (by decide +kernel)

private def box19567_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_15_gram18_right.bind (run row19567Orientation.signs 14 0xa098a8738043a0428731a890a296a394a09481939243914390434031))).map Grid.toRows)
private def box19567_15_gram20_run0 : Option (Grid 12) := box19567_15_gram20_run0Rows.map Grid.ofRows
private theorem box19567_15_gram20_run0_eq : (box19567_15_gram18_right.bind (run row19567Orientation.signs 14 0xa098a8738043a0428731a890a296a394a09481939243914390434031)) = box19567_15_gram20_run0 := by decide +kernel

private theorem box19567_15_gram20_run : box19567_15_gram18_right.bind (run row19567Orientation.signs 14 0xa098a8738043a0428731a890a296a394a09481939243914390434031) = box19567_15_gram20_run0 :=
  box19567_15_gram20_run0_eq

def box19567_15_gram20 : Tree 12 := .close 14 0xa098a8738043a0428731a890a296a394a09481939243914390434031
private theorem box19567_15_gram20_checked : box19567_15_gram20.checkToFrom row19567Orientation.signs (fun _ => false) box19567_15_gram18_right = true :=
  Tree.checkToFrom_close_eq box19567_15_gram20_run (by decide +kernel)

def box19567_15_gram18 : Tree 12 := .split 2 0xa8948493 3 4 (96400643942885) box19567_15_gram19 box19567_15_gram20
private theorem box19567_15_gram18_checked : box19567_15_gram18.checkToFrom row19567Orientation.signs (fun _ => false) box19567_15_gram14_right = true :=
  Tree.checkToFrom_split_eq box19567_15_gram18_run box19567_15_gram18_left_eq box19567_15_gram18_right_eq box19567_15_gram19_checked box19567_15_gram20_checked

def box19567_15_gram14 : Tree 12 := .split 5 0x65326394a2949243a041 3 9 (142265425513499) box19567_15_gram15 box19567_15_gram18
private theorem box19567_15_gram14_checked : box19567_15_gram14.checkToFrom row19567Orientation.signs (fun _ => false) box19567_15_gram10_right = true :=
  Tree.checkToFrom_split_eq box19567_15_gram14_run box19567_15_gram14_left_eq box19567_15_gram14_right_eq box19567_15_gram15_checked box19567_15_gram18_checked

def box19567_15_gram10 : Tree 12 := .split 1 0x9031 3 4 (75518390487554) box19567_15_gram11 box19567_15_gram14
private theorem box19567_15_gram10_checked : box19567_15_gram10.checkToFrom row19567Orientation.signs (fun _ => false) box19567_15_gram9_left = true :=
  Tree.checkToFrom_split_eq box19567_15_gram10_run box19567_15_gram10_left_eq box19567_15_gram10_right_eq box19567_15_gram11_checked box19567_15_gram14_checked

private def box19567_15_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_15_gram9_right.bind (run row19567Orientation.signs 1 0x8193))).map Grid.toRows)
private def box19567_15_gram21_run0 : Option (Grid 12) := box19567_15_gram21_run0Rows.map Grid.ofRows
private theorem box19567_15_gram21_run0_eq : (box19567_15_gram9_right.bind (run row19567Orientation.signs 1 0x8193)) = box19567_15_gram21_run0 := by decide +kernel

private theorem box19567_15_gram21_run : box19567_15_gram9_right.bind (run row19567Orientation.signs 1 0x8193) = box19567_15_gram21_run0 :=
  box19567_15_gram21_run0_eq

private def box19567_15_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_15_gram21_run0 0 0 3 4 (75518390487554) false).map Grid.toRows)
private def box19567_15_gram21_left : Option (Grid 12) := box19567_15_gram21_leftRows.map Grid.ofRows
private theorem box19567_15_gram21_left_eq : splitChild? row19567Orientation.signs box19567_15_gram21_run0 0 0 3 4 (75518390487554) false = box19567_15_gram21_left := by decide +kernel

private def box19567_15_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_15_gram21_run0 0 0 3 4 (75518390487554) true).map Grid.toRows)
private def box19567_15_gram21_right : Option (Grid 12) := box19567_15_gram21_rightRows.map Grid.ofRows
private theorem box19567_15_gram21_right_eq : splitChild? row19567Orientation.signs box19567_15_gram21_run0 0 0 3 4 (75518390487554) true = box19567_15_gram21_right := by decide +kernel

private def box19567_15_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_15_gram21_left.bind (run row19567Orientation.signs 22 0x869497a184909764804376a14051849076a4978374a1546140519031a1946194914381439043543284315431))).map Grid.toRows)
private def box19567_15_gram22_run0 : Option (Grid 12) := box19567_15_gram22_run0Rows.map Grid.ofRows
private theorem box19567_15_gram22_run0_eq : (box19567_15_gram21_left.bind (run row19567Orientation.signs 22 0x869497a184909764804376a14051849076a4978374a1546140519031a1946194914381439043543284315431)) = box19567_15_gram22_run0 := by decide +kernel

private theorem box19567_15_gram22_run : box19567_15_gram21_left.bind (run row19567Orientation.signs 22 0x869497a184909764804376a14051849076a4978374a1546140519031a1946194914381439043543284315431) = box19567_15_gram22_run0 :=
  box19567_15_gram22_run0_eq

private def box19567_15_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_15_gram22_run0 0 0 3 9 (187221046937459) false).map Grid.toRows)
private def box19567_15_gram22_left : Option (Grid 12) := box19567_15_gram22_leftRows.map Grid.ofRows
private theorem box19567_15_gram22_left_eq : splitChild? row19567Orientation.signs box19567_15_gram22_run0 0 0 3 9 (187221046937459) false = box19567_15_gram22_left := by decide +kernel

private def box19567_15_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_15_gram22_run0 0 0 3 9 (187221046937459) true).map Grid.toRows)
private def box19567_15_gram22_right : Option (Grid 12) := box19567_15_gram22_rightRows.map Grid.ofRows
private theorem box19567_15_gram22_right_eq : splitChild? row19567Orientation.signs box19567_15_gram22_run0 0 0 3 9 (187221046937459) true = box19567_15_gram22_right := by decide +kernel

private def box19567_15_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_15_gram22_left.bind (run row19567Orientation.signs 5 0x41a991a7a19797838761))).map Grid.toRows)
private def box19567_15_gram23_run0 : Option (Grid 12) := box19567_15_gram23_run0Rows.map Grid.ofRows
private theorem box19567_15_gram23_run0_eq : (box19567_15_gram22_left.bind (run row19567Orientation.signs 5 0x41a991a7a19797838761)) = box19567_15_gram23_run0 := by decide +kernel

private theorem box19567_15_gram23_run : box19567_15_gram22_left.bind (run row19567Orientation.signs 5 0x41a991a7a19797838761) = box19567_15_gram23_run0 :=
  box19567_15_gram23_run0_eq

def box19567_15_gram23 : Tree 12 := .close 5 0x41a991a7a19797838761
private theorem box19567_15_gram23_checked : box19567_15_gram23.checkToFrom row19567Orientation.signs (fun _ => false) box19567_15_gram22_left = true :=
  Tree.checkToFrom_close_eq box19567_15_gram23_run (by decide +kernel)

private def box19567_15_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_15_gram22_right.bind (run row19567Orientation.signs 5 0xa197a194978391438761))).map Grid.toRows)
private def box19567_15_gram24_run0 : Option (Grid 12) := box19567_15_gram24_run0Rows.map Grid.ofRows
private theorem box19567_15_gram24_run0_eq : (box19567_15_gram22_right.bind (run row19567Orientation.signs 5 0xa197a194978391438761)) = box19567_15_gram24_run0 := by decide +kernel

private theorem box19567_15_gram24_run : box19567_15_gram22_right.bind (run row19567Orientation.signs 5 0xa197a194978391438761) = box19567_15_gram24_run0 :=
  box19567_15_gram24_run0_eq

def box19567_15_gram24 : Tree 12 := .close 5 0xa197a194978391438761
private theorem box19567_15_gram24_checked : box19567_15_gram24.checkToFrom row19567Orientation.signs (fun _ => false) box19567_15_gram22_right = true :=
  Tree.checkToFrom_close_eq box19567_15_gram24_run (by decide +kernel)

def box19567_15_gram22 : Tree 12 := .split 22 0x869497a184909764804376a14051849076a4978374a1546140519031a1946194914381439043543284315431 3 9 (187221046937459) box19567_15_gram23 box19567_15_gram24
private theorem box19567_15_gram22_checked : box19567_15_gram22.checkToFrom row19567Orientation.signs (fun _ => false) box19567_15_gram21_left = true :=
  Tree.checkToFrom_split_eq box19567_15_gram22_run box19567_15_gram22_left_eq box19567_15_gram22_right_eq box19567_15_gram23_checked box19567_15_gram24_checked

private def box19567_15_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_15_gram21_right.bind (run row19567Orientation.signs 2 0xa0414031))).map Grid.toRows)
private def box19567_15_gram25_run0 : Option (Grid 12) := box19567_15_gram25_run0Rows.map Grid.ofRows
private theorem box19567_15_gram25_run0_eq : (box19567_15_gram21_right.bind (run row19567Orientation.signs 2 0xa0414031)) = box19567_15_gram25_run0 := by decide +kernel

private theorem box19567_15_gram25_run : box19567_15_gram21_right.bind (run row19567Orientation.signs 2 0xa0414031) = box19567_15_gram25_run0 :=
  box19567_15_gram25_run0_eq

private def box19567_15_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_15_gram25_run0 0 0 3 9 (187221046937459) false).map Grid.toRows)
private def box19567_15_gram25_left : Option (Grid 12) := box19567_15_gram25_leftRows.map Grid.ofRows
private theorem box19567_15_gram25_left_eq : splitChild? row19567Orientation.signs box19567_15_gram25_run0 0 0 3 9 (187221046937459) false = box19567_15_gram25_left := by decide +kernel

private def box19567_15_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_15_gram25_run0 0 0 3 9 (187221046937459) true).map Grid.toRows)
private def box19567_15_gram25_right : Option (Grid 12) := box19567_15_gram25_rightRows.map Grid.ofRows
private theorem box19567_15_gram25_right_eq : splitChild? row19567Orientation.signs box19567_15_gram25_run0 0 0 3 9 (187221046937459) true = box19567_15_gram25_right := by decide +kernel

private def box19567_15_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_15_gram25_left.bind (run row19567Orientation.signs 3 0xa89484939031))).map Grid.toRows)
private def box19567_15_gram26_run0 : Option (Grid 12) := box19567_15_gram26_run0Rows.map Grid.ofRows
private theorem box19567_15_gram26_run0_eq : (box19567_15_gram25_left.bind (run row19567Orientation.signs 3 0xa89484939031)) = box19567_15_gram26_run0 := by decide +kernel

private theorem box19567_15_gram26_run : box19567_15_gram25_left.bind (run row19567Orientation.signs 3 0xa89484939031) = box19567_15_gram26_run0 :=
  box19567_15_gram26_run0_eq

private def box19567_15_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_15_gram26_run0 0 0 3 4 (96400643942885) false).map Grid.toRows)
private def box19567_15_gram26_left : Option (Grid 12) := box19567_15_gram26_leftRows.map Grid.ofRows
private theorem box19567_15_gram26_left_eq : splitChild? row19567Orientation.signs box19567_15_gram26_run0 0 0 3 4 (96400643942885) false = box19567_15_gram26_left := by decide +kernel

private def box19567_15_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_15_gram26_run0 0 0 3 4 (96400643942885) true).map Grid.toRows)
private def box19567_15_gram26_right : Option (Grid 12) := box19567_15_gram26_rightRows.map Grid.ofRows
private theorem box19567_15_gram26_right_eq : splitChild? row19567Orientation.signs box19567_15_gram26_run0 0 0 3 4 (96400643942885) true = box19567_15_gram26_right := by decide +kernel

private def box19567_15_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_15_gram26_left.bind (run row19567Orientation.signs 32 0xa397a387a89686a4869487a39783a87397a187a197a087a0a890849090a870a39783a8738753854381435432a89084903240a394a194a09491439043804354314031))).map Grid.toRows)
private def box19567_15_gram27_run0 : Option (Grid 12) := box19567_15_gram27_run0Rows.map Grid.ofRows
private theorem box19567_15_gram27_run0_eq : (box19567_15_gram26_left.bind (run row19567Orientation.signs 32 0xa397a387a89686a4869487a39783a87397a187a197a087a0a890849090a870a39783a8738753854381435432a89084903240a394a194a09491439043804354314031)) = box19567_15_gram27_run0 := by decide +kernel

private def box19567_15_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_15_gram27_run0.bind (run row19567Orientation.signs 1 0xa397))).map Grid.toRows)
private def box19567_15_gram27_run32 : Option (Grid 12) := box19567_15_gram27_run32Rows.map Grid.ofRows
private theorem box19567_15_gram27_run32_eq : (box19567_15_gram27_run0.bind (run row19567Orientation.signs 1 0xa397)) = box19567_15_gram27_run32 := by decide +kernel

private theorem box19567_15_gram27_run : box19567_15_gram26_left.bind (run row19567Orientation.signs 33 0xa397a387a89686a4869487a39783a87397a187a197a087a0a890849090a870a39783a8738753854381435432a89084903240a394a194a09491439043804354314031) = box19567_15_gram27_run32 :=
  run_from_eq row19567Orientation.signs 32 1 0xa397a387a89686a4869487a39783a87397a187a197a087a0a890849090a870a39783a8738753854381435432a89084903240a394a194a09491439043804354314031 box19567_15_gram27_run0_eq (box19567_15_gram27_run32_eq)

def box19567_15_gram27 : Tree 12 := .close 33 0xa397a387a89686a4869487a39783a87397a187a197a087a0a890849090a870a39783a8738753854381435432a89084903240a394a194a09491439043804354314031
private theorem box19567_15_gram27_checked : box19567_15_gram27.checkToFrom row19567Orientation.signs (fun _ => false) box19567_15_gram26_left = true :=
  Tree.checkToFrom_close_eq box19567_15_gram27_run (by decide +kernel)

private def box19567_15_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_15_gram26_right.bind (run row19567Orientation.signs 9 0x83a9a398a8738731a890a394a09481439043))).map Grid.toRows)
private def box19567_15_gram28_run0 : Option (Grid 12) := box19567_15_gram28_run0Rows.map Grid.ofRows
private theorem box19567_15_gram28_run0_eq : (box19567_15_gram26_right.bind (run row19567Orientation.signs 9 0x83a9a398a8738731a890a394a09481439043)) = box19567_15_gram28_run0 := by decide +kernel

private theorem box19567_15_gram28_run : box19567_15_gram26_right.bind (run row19567Orientation.signs 9 0x83a9a398a8738731a890a394a09481439043) = box19567_15_gram28_run0 :=
  box19567_15_gram28_run0_eq

def box19567_15_gram28 : Tree 12 := .close 9 0x83a9a398a8738731a890a394a09481439043
private theorem box19567_15_gram28_checked : box19567_15_gram28.checkToFrom row19567Orientation.signs (fun _ => false) box19567_15_gram26_right = true :=
  Tree.checkToFrom_close_eq box19567_15_gram28_run (by decide +kernel)

def box19567_15_gram26 : Tree 12 := .split 3 0xa89484939031 3 4 (96400643942885) box19567_15_gram27 box19567_15_gram28
private theorem box19567_15_gram26_checked : box19567_15_gram26.checkToFrom row19567Orientation.signs (fun _ => false) box19567_15_gram25_left = true :=
  Tree.checkToFrom_split_eq box19567_15_gram26_run box19567_15_gram26_left_eq box19567_15_gram26_right_eq box19567_15_gram27_checked box19567_15_gram28_checked

private def box19567_15_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_15_gram25_right.bind (run row19567Orientation.signs 6 0x76a474a1a194849391439031))).map Grid.toRows)
private def box19567_15_gram29_run0 : Option (Grid 12) := box19567_15_gram29_run0Rows.map Grid.ofRows
private theorem box19567_15_gram29_run0_eq : (box19567_15_gram25_right.bind (run row19567Orientation.signs 6 0x76a474a1a194849391439031)) = box19567_15_gram29_run0 := by decide +kernel

private theorem box19567_15_gram29_run : box19567_15_gram25_right.bind (run row19567Orientation.signs 6 0x76a474a1a194849391439031) = box19567_15_gram29_run0 :=
  box19567_15_gram29_run0_eq

private def box19567_15_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_15_gram29_run0 0 0 3 4 (96400643942885) false).map Grid.toRows)
private def box19567_15_gram29_left : Option (Grid 12) := box19567_15_gram29_leftRows.map Grid.ofRows
private theorem box19567_15_gram29_left_eq : splitChild? row19567Orientation.signs box19567_15_gram29_run0 0 0 3 4 (96400643942885) false = box19567_15_gram29_left := by decide +kernel

private def box19567_15_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_15_gram29_run0 0 0 3 4 (96400643942885) true).map Grid.toRows)
private def box19567_15_gram29_right : Option (Grid 12) := box19567_15_gram29_rightRows.map Grid.ofRows
private theorem box19567_15_gram29_right_eq : splitChild? row19567Orientation.signs box19567_15_gram29_run0 0 0 3 4 (96400643942885) true = box19567_15_gram29_right := by decide +kernel

private def box19567_15_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_15_gram29_left.bind (run row19567Orientation.signs 20 0x41a991a7a19771a497837483876397a1876186949764978376a184906394a1949143814390438043))).map Grid.toRows)
private def box19567_15_gram30_run0 : Option (Grid 12) := box19567_15_gram30_run0Rows.map Grid.ofRows
private theorem box19567_15_gram30_run0_eq : (box19567_15_gram29_left.bind (run row19567Orientation.signs 20 0x41a991a7a19771a497837483876397a1876186949764978376a184906394a1949143814390438043)) = box19567_15_gram30_run0 := by decide +kernel

private theorem box19567_15_gram30_run : box19567_15_gram29_left.bind (run row19567Orientation.signs 20 0x41a991a7a19771a497837483876397a1876186949764978376a184906394a1949143814390438043) = box19567_15_gram30_run0 :=
  box19567_15_gram30_run0_eq

def box19567_15_gram30 : Tree 12 := .close 20 0x41a991a7a19771a497837483876397a1876186949764978376a184906394a1949143814390438043
private theorem box19567_15_gram30_checked : box19567_15_gram30.checkToFrom row19567Orientation.signs (fun _ => false) box19567_15_gram29_left = true :=
  Tree.checkToFrom_close_eq box19567_15_gram30_run (by decide +kernel)

private def box19567_15_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_15_gram29_right.bind (run row19567Orientation.signs 24 0xa097a07397a1703171a991a7a197978397a170818761869497649783814376a1849076a4a394a194a094748391439043))).map Grid.toRows)
private def box19567_15_gram31_run0 : Option (Grid 12) := box19567_15_gram31_run0Rows.map Grid.ofRows
private theorem box19567_15_gram31_run0_eq : (box19567_15_gram29_right.bind (run row19567Orientation.signs 24 0xa097a07397a1703171a991a7a197978397a170818761869497649783814376a1849076a4a394a194a094748391439043)) = box19567_15_gram31_run0 := by decide +kernel

private theorem box19567_15_gram31_run : box19567_15_gram29_right.bind (run row19567Orientation.signs 24 0xa097a07397a1703171a991a7a197978397a170818761869497649783814376a1849076a4a394a194a094748391439043) = box19567_15_gram31_run0 :=
  box19567_15_gram31_run0_eq

def box19567_15_gram31 : Tree 12 := .close 24 0xa097a07397a1703171a991a7a197978397a170818761869497649783814376a1849076a4a394a194a094748391439043
private theorem box19567_15_gram31_checked : box19567_15_gram31.checkToFrom row19567Orientation.signs (fun _ => false) box19567_15_gram29_right = true :=
  Tree.checkToFrom_close_eq box19567_15_gram31_run (by decide +kernel)

def box19567_15_gram29 : Tree 12 := .split 6 0x76a474a1a194849391439031 3 4 (96400643942885) box19567_15_gram30 box19567_15_gram31
private theorem box19567_15_gram29_checked : box19567_15_gram29.checkToFrom row19567Orientation.signs (fun _ => false) box19567_15_gram25_right = true :=
  Tree.checkToFrom_split_eq box19567_15_gram29_run box19567_15_gram29_left_eq box19567_15_gram29_right_eq box19567_15_gram30_checked box19567_15_gram31_checked

def box19567_15_gram25 : Tree 12 := .split 2 0xa0414031 3 9 (187221046937459) box19567_15_gram26 box19567_15_gram29
private theorem box19567_15_gram25_checked : box19567_15_gram25.checkToFrom row19567Orientation.signs (fun _ => false) box19567_15_gram21_right = true :=
  Tree.checkToFrom_split_eq box19567_15_gram25_run box19567_15_gram25_left_eq box19567_15_gram25_right_eq box19567_15_gram26_checked box19567_15_gram29_checked

def box19567_15_gram21 : Tree 12 := .split 1 0x8193 3 4 (75518390487554) box19567_15_gram22 box19567_15_gram25
private theorem box19567_15_gram21_checked : box19567_15_gram21.checkToFrom row19567Orientation.signs (fun _ => false) box19567_15_gram9_right = true :=
  Tree.checkToFrom_split_eq box19567_15_gram21_run box19567_15_gram21_left_eq box19567_15_gram21_right_eq box19567_15_gram22_checked box19567_15_gram25_checked

def box19567_15_gram9 : Tree 12 := .split 0 0x0 3 9 (164743236225479) box19567_15_gram10 box19567_15_gram21
private theorem box19567_15_gram9_checked : box19567_15_gram9.checkToFrom row19567Orientation.signs (fun _ => false) box19567_15_gram8_left = true :=
  Tree.checkToFrom_split_eq box19567_15_gram9_run box19567_15_gram9_left_eq box19567_15_gram9_right_eq box19567_15_gram10_checked box19567_15_gram21_checked

private theorem box19567_15_gram32_run : box19567_15_gram8_right.bind (run row19567Orientation.signs 0 0x0) = box19567_15_gram8_right :=
  run_from_zero row19567Orientation.signs 0 box19567_15_gram8_right

private def box19567_15_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_15_gram8_right 0 0 3 9 (164743236225479) false).map Grid.toRows)
private def box19567_15_gram32_left : Option (Grid 12) := box19567_15_gram32_leftRows.map Grid.ofRows
private theorem box19567_15_gram32_left_eq : splitChild? row19567Orientation.signs box19567_15_gram8_right 0 0 3 9 (164743236225479) false = box19567_15_gram32_left := by decide +kernel

private def box19567_15_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_15_gram8_right 0 0 3 9 (164743236225479) true).map Grid.toRows)
private def box19567_15_gram32_right : Option (Grid 12) := box19567_15_gram32_rightRows.map Grid.ofRows
private theorem box19567_15_gram32_right_eq : splitChild? row19567Orientation.signs box19567_15_gram8_right 0 0 3 9 (164743236225479) true = box19567_15_gram32_right := by decide +kernel

private def box19567_15_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_15_gram32_left.bind (run row19567Orientation.signs 11 0x91a4a174a2639031743063a963949143403143a9a394))).map Grid.toRows)
private def box19567_15_gram33_run0 : Option (Grid 12) := box19567_15_gram33_run0Rows.map Grid.ofRows
private theorem box19567_15_gram33_run0_eq : (box19567_15_gram32_left.bind (run row19567Orientation.signs 11 0x91a4a174a2639031743063a963949143403143a9a394)) = box19567_15_gram33_run0 := by decide +kernel

private theorem box19567_15_gram33_run : box19567_15_gram32_left.bind (run row19567Orientation.signs 11 0x91a4a174a2639031743063a963949143403143a9a394) = box19567_15_gram33_run0 :=
  box19567_15_gram33_run0_eq

private def box19567_15_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_15_gram33_run0 0 0 3 4 (146676309739609) false).map Grid.toRows)
private def box19567_15_gram33_left : Option (Grid 12) := box19567_15_gram33_leftRows.map Grid.ofRows
private theorem box19567_15_gram33_left_eq : splitChild? row19567Orientation.signs box19567_15_gram33_run0 0 0 3 4 (146676309739609) false = box19567_15_gram33_left := by decide +kernel

private def box19567_15_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_15_gram33_run0 0 0 3 4 (146676309739609) true).map Grid.toRows)
private def box19567_15_gram33_right : Option (Grid 12) := box19567_15_gram33_rightRows.map Grid.ofRows
private theorem box19567_15_gram33_right_eq : splitChild? row19567Orientation.signs box19567_15_gram33_run0 0 0 3 4 (146676309739609) true = box19567_15_gram33_right := by decide +kernel

private def box19567_15_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_15_gram33_left.bind (run row19567Orientation.signs 32 0xa296926481438490324090626052604242315021213092642143324042312130324097615361423121306194324076a491a4a17474834231849021309062605260426532873142315021324021308694609497649753814321439562423184903240213076a490a49264a0424231324074302130a2966394a09492439143a0439043704340313240))).map Grid.toRows)
private def box19567_15_gram34_run0 : Option (Grid 12) := box19567_15_gram34_run0Rows.map Grid.ofRows
private theorem box19567_15_gram34_run0_eq : (box19567_15_gram33_left.bind (run row19567Orientation.signs 32 0xa296926481438490324090626052604242315021213092642143324042312130324097615361423121306194324076a491a4a17474834231849021309062605260426532873142315021324021308694609497649753814321439562423184903240213076a490a49264a0424231324074302130a2966394a09492439143a0439043704340313240)) = box19567_15_gram34_run0 := by decide +kernel

private def box19567_15_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_15_gram34_run0.bind (run row19567Orientation.signs 32 0xa296926481438490324090626052604242315021213092642143324042312130324097615361423121306194324076a491a4a1747483423184902130906260526042653287314231))).map Grid.toRows)
private def box19567_15_gram34_run32 : Option (Grid 12) := box19567_15_gram34_run32Rows.map Grid.ofRows
private theorem box19567_15_gram34_run32_eq : (box19567_15_gram34_run0.bind (run row19567Orientation.signs 32 0xa296926481438490324090626052604242315021213092642143324042312130324097615361423121306194324076a491a4a1747483423184902130906260526042653287314231)) = box19567_15_gram34_run32 := by decide +kernel

private def box19567_15_gram34_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_15_gram34_run32.bind (run row19567Orientation.signs 4 0xa296926481438490))).map Grid.toRows)
private def box19567_15_gram34_run64 : Option (Grid 12) := box19567_15_gram34_run64Rows.map Grid.ofRows
private theorem box19567_15_gram34_run64_eq : (box19567_15_gram34_run32.bind (run row19567Orientation.signs 4 0xa296926481438490)) = box19567_15_gram34_run64 := by decide +kernel

private theorem box19567_15_gram34_run : box19567_15_gram33_left.bind (run row19567Orientation.signs 68 0xa296926481438490324090626052604242315021213092642143324042312130324097615361423121306194324076a491a4a17474834231849021309062605260426532873142315021324021308694609497649753814321439562423184903240213076a490a49264a0424231324074302130a2966394a09492439143a0439043704340313240) = box19567_15_gram34_run64 :=
  run_from_eq row19567Orientation.signs 32 36 0xa296926481438490324090626052604242315021213092642143324042312130324097615361423121306194324076a491a4a17474834231849021309062605260426532873142315021324021308694609497649753814321439562423184903240213076a490a49264a0424231324074302130a2966394a09492439143a0439043704340313240 box19567_15_gram34_run0_eq (run_from_eq row19567Orientation.signs 32 4 0xa296926481438490324090626052604242315021213092642143324042312130324097615361423121306194324076a491a4a1747483423184902130906260526042653287314231 box19567_15_gram34_run32_eq (box19567_15_gram34_run64_eq))

private def box19567_15_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_15_gram34_run64 0 0 3 9 (142265425513499) false).map Grid.toRows)
private def box19567_15_gram34_left : Option (Grid 12) := box19567_15_gram34_leftRows.map Grid.ofRows
private theorem box19567_15_gram34_left_eq : splitChild? row19567Orientation.signs box19567_15_gram34_run64 0 0 3 9 (142265425513499) false = box19567_15_gram34_left := by decide +kernel

private def box19567_15_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_15_gram34_run64 0 0 3 9 (142265425513499) true).map Grid.toRows)
private def box19567_15_gram34_right : Option (Grid 12) := box19567_15_gram34_rightRows.map Grid.ofRows
private theorem box19567_15_gram34_right_eq : splitChild? row19567Orientation.signs box19567_15_gram34_run64 0 0 3 9 (142265425513499) true = box19567_15_gram34_right := by decide +kernel

private def box19567_15_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_15_gram34_left.bind (run row19567Orientation.signs 32 0x5021213032a9a39797a6a29676a421a492a3978374a2506276327261423132a02130321072a9a29676a461a421a4a0946094a174926487939783726374a290626052a04287917691976142319031502172302130321063a970a9a29661a421a4a3946394a194a0946094926497837253914390439062a042873142312130))).map Grid.toRows)
private def box19567_15_gram35_run0 : Option (Grid 12) := box19567_15_gram35_run0Rows.map Grid.ofRows
private theorem box19567_15_gram35_run0_eq : (box19567_15_gram34_left.bind (run row19567Orientation.signs 32 0x5021213032a9a39797a6a29676a421a492a3978374a2506276327261423132a02130321072a9a29676a461a421a4a0946094a174926487939783726374a290626052a04287917691976142319031502172302130321063a970a9a29661a421a4a3946394a194a0946094926497837253914390439062a042873142312130)) = box19567_15_gram35_run0 := by decide +kernel

private def box19567_15_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_15_gram35_run0.bind (run row19567Orientation.signs 31 0x5021213032a9a39797a6a29676a421a492a3978374a2506276327261423132a02130321072a9a29676a461a421a4a0946094a174926487939783726374a2))).map Grid.toRows)
private def box19567_15_gram35_run32 : Option (Grid 12) := box19567_15_gram35_run32Rows.map Grid.ofRows
private theorem box19567_15_gram35_run32_eq : (box19567_15_gram35_run0.bind (run row19567Orientation.signs 31 0x5021213032a9a39797a6a29676a421a492a3978374a2506276327261423132a02130321072a9a29676a461a421a4a0946094a174926487939783726374a2)) = box19567_15_gram35_run32 := by decide +kernel

private theorem box19567_15_gram35_run : box19567_15_gram34_left.bind (run row19567Orientation.signs 63 0x5021213032a9a39797a6a29676a421a492a3978374a2506276327261423132a02130321072a9a29676a461a421a4a0946094a174926487939783726374a290626052a04287917691976142319031502172302130321063a970a9a29661a421a4a3946394a194a0946094926497837253914390439062a042873142312130) = box19567_15_gram35_run32 :=
  run_from_eq row19567Orientation.signs 32 31 0x5021213032a9a39797a6a29676a421a492a3978374a2506276327261423132a02130321072a9a29676a461a421a4a0946094a174926487939783726374a290626052a04287917691976142319031502172302130321063a970a9a29661a421a4a3946394a194a0946094926497837253914390439062a042873142312130 box19567_15_gram35_run0_eq (box19567_15_gram35_run32_eq)

def box19567_15_gram35 : Tree 12 := .close 63 0x5021213032a9a39797a6a29676a421a492a3978374a2506276327261423132a02130321072a9a29676a461a421a4a0946094a174926487939783726374a290626052a04287917691976142319031502172302130321063a970a9a29661a421a4a3946394a194a0946094926497837253914390439062a042873142312130
private theorem box19567_15_gram35_checked : box19567_15_gram35.checkToFrom row19567Orientation.signs (fun _ => false) box19567_15_gram34_left = true :=
  Tree.checkToFrom_close_eq box19567_15_gram35_run (by decide +kernel)

private def box19567_15_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_15_gram34_right.bind (run row19567Orientation.signs 32 0x947676a49783879176a974a997a676a47694978374a29761876172a976a461949783726374a2876172a976a491a4a17474a28691723070a997837253a042536187316394619481939143))).map Grid.toRows)
private def box19567_15_gram36_run0 : Option (Grid 12) := box19567_15_gram36_run0Rows.map Grid.ofRows
private theorem box19567_15_gram36_run0_eq : (box19567_15_gram34_right.bind (run row19567Orientation.signs 32 0x947676a49783879176a974a997a676a47694978374a29761876172a976a461949783726374a2876172a976a491a4a17474a28691723070a997837253a042536187316394619481939143)) = box19567_15_gram36_run0 := by decide +kernel

private def box19567_15_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_15_gram36_run0.bind (run row19567Orientation.signs 5 0x947676a49783879176a9))).map Grid.toRows)
private def box19567_15_gram36_run32 : Option (Grid 12) := box19567_15_gram36_run32Rows.map Grid.ofRows
private theorem box19567_15_gram36_run32_eq : (box19567_15_gram36_run0.bind (run row19567Orientation.signs 5 0x947676a49783879176a9)) = box19567_15_gram36_run32 := by decide +kernel

private theorem box19567_15_gram36_run : box19567_15_gram34_right.bind (run row19567Orientation.signs 37 0x947676a49783879176a974a997a676a47694978374a29761876172a976a461949783726374a2876172a976a491a4a17474a28691723070a997837253a042536187316394619481939143) = box19567_15_gram36_run32 :=
  run_from_eq row19567Orientation.signs 32 5 0x947676a49783879176a974a997a676a47694978374a29761876172a976a461949783726374a2876172a976a491a4a17474a28691723070a997837253a042536187316394619481939143 box19567_15_gram36_run0_eq (box19567_15_gram36_run32_eq)

def box19567_15_gram36 : Tree 12 := .close 37 0x947676a49783879176a974a997a676a47694978374a29761876172a976a461949783726374a2876172a976a491a4a17474a28691723070a997837253a042536187316394619481939143
private theorem box19567_15_gram36_checked : box19567_15_gram36.checkToFrom row19567Orientation.signs (fun _ => false) box19567_15_gram34_right = true :=
  Tree.checkToFrom_close_eq box19567_15_gram36_run (by decide +kernel)

def box19567_15_gram34 : Tree 12 := .split 68 0xa296926481438490324090626052604242315021213092642143324042312130324097615361423121306194324076a491a4a17474834231849021309062605260426532873142315021324021308694609497649753814321439562423184903240213076a490a49264a0424231324074302130a2966394a09492439143a0439043704340313240 3 9 (142265425513499) box19567_15_gram35 box19567_15_gram36
private theorem box19567_15_gram34_checked : box19567_15_gram34.checkToFrom row19567Orientation.signs (fun _ => false) box19567_15_gram33_left = true :=
  Tree.checkToFrom_split_eq box19567_15_gram34_run box19567_15_gram34_left_eq box19567_15_gram34_right_eq box19567_15_gram35_checked box19567_15_gram36_checked

private def box19567_15_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_15_gram33_right.bind (run row19567Orientation.signs 32 0x7196917676a491a4769497837432a13287919761726193413241423143212130321072a6a29676a491a461a421a4a394a194a1749764a264926492a38193764391439741934174314231))).map Grid.toRows)
private def box19567_15_gram37_run0 : Option (Grid 12) := box19567_15_gram37_run0Rows.map Grid.ofRows
private theorem box19567_15_gram37_run0_eq : (box19567_15_gram33_right.bind (run row19567Orientation.signs 32 0x7196917676a491a4769497837432a13287919761726193413241423143212130321072a6a29676a491a461a421a4a394a194a1749764a264926492a38193764391439741934174314231)) = box19567_15_gram37_run0 := by decide +kernel

private def box19567_15_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_15_gram37_run0.bind (run row19567Orientation.signs 5 0x7196917676a491a47694))).map Grid.toRows)
private def box19567_15_gram37_run32 : Option (Grid 12) := box19567_15_gram37_run32Rows.map Grid.ofRows
private theorem box19567_15_gram37_run32_eq : (box19567_15_gram37_run0.bind (run row19567Orientation.signs 5 0x7196917676a491a47694)) = box19567_15_gram37_run32 := by decide +kernel

private theorem box19567_15_gram37_run : box19567_15_gram33_right.bind (run row19567Orientation.signs 37 0x7196917676a491a4769497837432a13287919761726193413241423143212130321072a6a29676a491a461a421a4a394a194a1749764a264926492a38193764391439741934174314231) = box19567_15_gram37_run32 :=
  run_from_eq row19567Orientation.signs 32 5 0x7196917676a491a4769497837432a13287919761726193413241423143212130321072a6a29676a491a461a421a4a394a194a1749764a264926492a38193764391439741934174314231 box19567_15_gram37_run0_eq (box19567_15_gram37_run32_eq)

def box19567_15_gram37 : Tree 12 := .close 37 0x7196917676a491a4769497837432a13287919761726193413241423143212130321072a6a29676a491a461a421a4a394a194a1749764a264926492a38193764391439741934174314231
private theorem box19567_15_gram37_checked : box19567_15_gram37.checkToFrom row19567Orientation.signs (fun _ => false) box19567_15_gram33_right = true :=
  Tree.checkToFrom_close_eq box19567_15_gram37_run (by decide +kernel)

def box19567_15_gram33 : Tree 12 := .split 11 0x91a4a174a2639031743063a963949143403143a9a394 3 4 (146676309739609) box19567_15_gram34 box19567_15_gram37
private theorem box19567_15_gram33_checked : box19567_15_gram33.checkToFrom row19567Orientation.signs (fun _ => false) box19567_15_gram32_left = true :=
  Tree.checkToFrom_split_eq box19567_15_gram33_run box19567_15_gram33_left_eq box19567_15_gram33_right_eq box19567_15_gram34_checked box19567_15_gram37_checked

private def box19567_15_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_15_gram32_right.bind (run row19567Orientation.signs 1 0x43a9))).map Grid.toRows)
private def box19567_15_gram38_run0 : Option (Grid 12) := box19567_15_gram38_run0Rows.map Grid.ofRows
private theorem box19567_15_gram38_run0_eq : (box19567_15_gram32_right.bind (run row19567Orientation.signs 1 0x43a9)) = box19567_15_gram38_run0 := by decide +kernel

private theorem box19567_15_gram38_run : box19567_15_gram32_right.bind (run row19567Orientation.signs 1 0x43a9) = box19567_15_gram38_run0 :=
  box19567_15_gram38_run0_eq

private def box19567_15_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_15_gram38_run0 0 0 3 4 (154153742939012) false).map Grid.toRows)
private def box19567_15_gram38_left : Option (Grid 12) := box19567_15_gram38_leftRows.map Grid.ofRows
private theorem box19567_15_gram38_left_eq : splitChild? row19567Orientation.signs box19567_15_gram38_run0 0 0 3 4 (154153742939012) false = box19567_15_gram38_left := by decide +kernel

private def box19567_15_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_15_gram38_run0 0 0 3 4 (154153742939012) true).map Grid.toRows)
private def box19567_15_gram38_right : Option (Grid 12) := box19567_15_gram38_rightRows.map Grid.ofRows
private theorem box19567_15_gram38_right_eq : splitChild? row19567Orientation.signs box19567_15_gram38_run0 0 0 3 4 (154153742939012) true = box19567_15_gram38_right := by decide +kernel

private def box19567_15_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_15_gram38_left.bind (run row19567Orientation.signs 7 0x3240423191a4a174a04174314031))).map Grid.toRows)
private def box19567_15_gram39_run0 : Option (Grid 12) := box19567_15_gram39_run0Rows.map Grid.ofRows
private theorem box19567_15_gram39_run0_eq : (box19567_15_gram38_left.bind (run row19567Orientation.signs 7 0x3240423191a4a174a04174314031)) = box19567_15_gram39_run0 := by decide +kernel

private theorem box19567_15_gram39_run : box19567_15_gram38_left.bind (run row19567Orientation.signs 7 0x3240423191a4a174a04174314031) = box19567_15_gram39_run0 :=
  box19567_15_gram39_run0_eq

private def box19567_15_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_15_gram39_run0 0 0 3 9 (187221046937459) false).map Grid.toRows)
private def box19567_15_gram39_left : Option (Grid 12) := box19567_15_gram39_leftRows.map Grid.ofRows
private theorem box19567_15_gram39_left_eq : splitChild? row19567Orientation.signs box19567_15_gram39_run0 0 0 3 9 (187221046937459) false = box19567_15_gram39_left := by decide +kernel

private def box19567_15_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_15_gram39_run0 0 0 3 9 (187221046937459) true).map Grid.toRows)
private def box19567_15_gram39_right : Option (Grid 12) := box19567_15_gram39_rightRows.map Grid.ofRows
private theorem box19567_15_gram39_right_eq : splitChild? row19567Orientation.signs box19567_15_gram39_run0 0 0 3 9 (187221046937459) true = box19567_15_gram39_right := by decide +kernel

private def box19567_15_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_15_gram39_left.bind (run row19567Orientation.signs 12 0x423121303240a263a894a394639484939243423190312130))).map Grid.toRows)
private def box19567_15_gram40_run0 : Option (Grid 12) := box19567_15_gram40_run0Rows.map Grid.ofRows
private theorem box19567_15_gram40_run0_eq : (box19567_15_gram39_left.bind (run row19567Orientation.signs 12 0x423121303240a263a894a394639484939243423190312130)) = box19567_15_gram40_run0 := by decide +kernel

private theorem box19567_15_gram40_run : box19567_15_gram39_left.bind (run row19567Orientation.signs 12 0x423121303240a263a894a394639484939243423190312130) = box19567_15_gram40_run0 :=
  box19567_15_gram40_run0_eq

private def box19567_15_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_15_gram40_run0 0 0 3 4 (135718320168614) false).map Grid.toRows)
private def box19567_15_gram40_left : Option (Grid 12) := box19567_15_gram40_leftRows.map Grid.ofRows
private theorem box19567_15_gram40_left_eq : splitChild? row19567Orientation.signs box19567_15_gram40_run0 0 0 3 4 (135718320168614) false = box19567_15_gram40_left := by decide +kernel

private def box19567_15_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_15_gram40_run0 0 0 3 4 (135718320168614) true).map Grid.toRows)
private def box19567_15_gram40_right : Option (Grid 12) := box19567_15_gram40_rightRows.map Grid.ofRows
private theorem box19567_15_gram40_right_eq : splitChild? row19567Orientation.signs box19567_15_gram40_run0 0 0 3 4 (135718320168614) true = box19567_15_gram40_right := by decide +kernel

private def box19567_15_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_15_gram40_left.bind (run row19567Orientation.signs 9 0x83a993a8a8738731a890a394a09481439043))).map Grid.toRows)
private def box19567_15_gram41_run0 : Option (Grid 12) := box19567_15_gram41_run0Rows.map Grid.ofRows
private theorem box19567_15_gram41_run0_eq : (box19567_15_gram40_left.bind (run row19567Orientation.signs 9 0x83a993a8a8738731a890a394a09481439043)) = box19567_15_gram41_run0 := by decide +kernel

private theorem box19567_15_gram41_run : box19567_15_gram40_left.bind (run row19567Orientation.signs 9 0x83a993a8a8738731a890a394a09481439043) = box19567_15_gram41_run0 :=
  box19567_15_gram41_run0_eq

def box19567_15_gram41 : Tree 12 := .close 9 0x83a993a8a8738731a890a394a09481439043
private theorem box19567_15_gram41_checked : box19567_15_gram41.checkToFrom row19567Orientation.signs (fun _ => false) box19567_15_gram40_left = true :=
  Tree.checkToFrom_close_eq box19567_15_gram41_run (by decide +kernel)

private def box19567_15_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_15_gram40_right.bind (run row19567Orientation.signs 19 0x20644062604260323241423140314321213032a9a29692642143423121303210639421433240))).map Grid.toRows)
private def box19567_15_gram42_run0 : Option (Grid 12) := box19567_15_gram42_run0Rows.map Grid.ofRows
private theorem box19567_15_gram42_run0_eq : (box19567_15_gram40_right.bind (run row19567Orientation.signs 19 0x20644062604260323241423140314321213032a9a29692642143423121303210639421433240)) = box19567_15_gram42_run0 := by decide +kernel

private theorem box19567_15_gram42_run : box19567_15_gram40_right.bind (run row19567Orientation.signs 19 0x20644062604260323241423140314321213032a9a29692642143423121303210639421433240) = box19567_15_gram42_run0 :=
  box19567_15_gram42_run0_eq

def box19567_15_gram42 : Tree 12 := .close 19 0x20644062604260323241423140314321213032a9a29692642143423121303210639421433240
private theorem box19567_15_gram42_checked : box19567_15_gram42.checkToFrom row19567Orientation.signs (fun _ => false) box19567_15_gram40_right = true :=
  Tree.checkToFrom_close_eq box19567_15_gram42_run (by decide +kernel)

def box19567_15_gram40 : Tree 12 := .split 12 0x423121303240a263a894a394639484939243423190312130 3 4 (135718320168614) box19567_15_gram41 box19567_15_gram42
private theorem box19567_15_gram40_checked : box19567_15_gram40.checkToFrom row19567Orientation.signs (fun _ => false) box19567_15_gram39_left = true :=
  Tree.checkToFrom_split_eq box19567_15_gram40_run box19567_15_gram40_left_eq box19567_15_gram40_right_eq box19567_15_gram41_checked box19567_15_gram42_checked

private def box19567_15_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_15_gram39_right.bind (run row19567Orientation.signs 21 0x21303240423121309264324092a4a26442312130a296a26392403240a394639490839043423190312130))).map Grid.toRows)
private def box19567_15_gram43_run0 : Option (Grid 12) := box19567_15_gram43_run0Rows.map Grid.ofRows
private theorem box19567_15_gram43_run0_eq : (box19567_15_gram39_right.bind (run row19567Orientation.signs 21 0x21303240423121309264324092a4a26442312130a296a26392403240a394639490839043423190312130)) = box19567_15_gram43_run0 := by decide +kernel

private theorem box19567_15_gram43_run : box19567_15_gram39_right.bind (run row19567Orientation.signs 21 0x21303240423121309264324092a4a26442312130a296a26392403240a394639490839043423190312130) = box19567_15_gram43_run0 :=
  box19567_15_gram43_run0_eq

private def box19567_15_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_15_gram43_run0 0 0 3 4 (135718320168614) false).map Grid.toRows)
private def box19567_15_gram43_left : Option (Grid 12) := box19567_15_gram43_leftRows.map Grid.ofRows
private theorem box19567_15_gram43_left_eq : splitChild? row19567Orientation.signs box19567_15_gram43_run0 0 0 3 4 (135718320168614) false = box19567_15_gram43_left := by decide +kernel

private def box19567_15_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_15_gram43_run0 0 0 3 4 (135718320168614) true).map Grid.toRows)
private def box19567_15_gram43_right : Option (Grid 12) := box19567_15_gram43_rightRows.map Grid.ofRows
private theorem box19567_15_gram43_right_eq : splitChild? row19567Orientation.signs box19567_15_gram43_run0 0 0 3 4 (135718320168614) true = box19567_15_gram43_right := by decide +kernel

private def box19567_15_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_15_gram43_left.bind (run row19567Orientation.signs 32 0xa37272a17261762172a072302130a32070a9a296a094926490649783214390626042603276a17081873142313240213076a46394a19461946094748391438143403184903240))).map Grid.toRows)
private def box19567_15_gram44_run0 : Option (Grid 12) := box19567_15_gram44_run0Rows.map Grid.ofRows
private theorem box19567_15_gram44_run0_eq : (box19567_15_gram43_left.bind (run row19567Orientation.signs 32 0xa37272a17261762172a072302130a32070a9a296a094926490649783214390626042603276a17081873142313240213076a46394a19461946094748391438143403184903240)) = box19567_15_gram44_run0 := by decide +kernel

private def box19567_15_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_15_gram44_run0.bind (run row19567Orientation.signs 3 0xa37272a17261))).map Grid.toRows)
private def box19567_15_gram44_run32 : Option (Grid 12) := box19567_15_gram44_run32Rows.map Grid.ofRows
private theorem box19567_15_gram44_run32_eq : (box19567_15_gram44_run0.bind (run row19567Orientation.signs 3 0xa37272a17261)) = box19567_15_gram44_run32 := by decide +kernel

private theorem box19567_15_gram44_run : box19567_15_gram43_left.bind (run row19567Orientation.signs 35 0xa37272a17261762172a072302130a32070a9a296a094926490649783214390626042603276a17081873142313240213076a46394a19461946094748391438143403184903240) = box19567_15_gram44_run32 :=
  run_from_eq row19567Orientation.signs 32 3 0xa37272a17261762172a072302130a32070a9a296a094926490649783214390626042603276a17081873142313240213076a46394a19461946094748391438143403184903240 box19567_15_gram44_run0_eq (box19567_15_gram44_run32_eq)

def box19567_15_gram44 : Tree 12 := .close 35 0xa37272a17261762172a072302130a32070a9a296a094926490649783214390626042603276a17081873142313240213076a46394a19461946094748391438143403184903240
private theorem box19567_15_gram44_checked : box19567_15_gram44.checkToFrom row19567Orientation.signs (fun _ => false) box19567_15_gram43_left = true :=
  Tree.checkToFrom_close_eq box19567_15_gram44_run (by decide +kernel)

private def box19567_15_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_15_gram43_right.bind (run row19567Orientation.signs 7 0x3241213032a9a296a39492644231))).map Grid.toRows)
private def box19567_15_gram45_run0 : Option (Grid 12) := box19567_15_gram45_run0Rows.map Grid.ofRows
private theorem box19567_15_gram45_run0_eq : (box19567_15_gram43_right.bind (run row19567Orientation.signs 7 0x3241213032a9a296a39492644231)) = box19567_15_gram45_run0 := by decide +kernel

private theorem box19567_15_gram45_run : box19567_15_gram43_right.bind (run row19567Orientation.signs 7 0x3241213032a9a296a39492644231) = box19567_15_gram45_run0 :=
  box19567_15_gram45_run0_eq

def box19567_15_gram45 : Tree 12 := .close 7 0x3241213032a9a296a39492644231
private theorem box19567_15_gram45_checked : box19567_15_gram45.checkToFrom row19567Orientation.signs (fun _ => false) box19567_15_gram43_right = true :=
  Tree.checkToFrom_close_eq box19567_15_gram45_run (by decide +kernel)

def box19567_15_gram43 : Tree 12 := .split 21 0x21303240423121309264324092a4a26442312130a296a26392403240a394639490839043423190312130 3 4 (135718320168614) box19567_15_gram44 box19567_15_gram45
private theorem box19567_15_gram43_checked : box19567_15_gram43.checkToFrom row19567Orientation.signs (fun _ => false) box19567_15_gram39_right = true :=
  Tree.checkToFrom_split_eq box19567_15_gram43_run box19567_15_gram43_left_eq box19567_15_gram43_right_eq box19567_15_gram44_checked box19567_15_gram45_checked

def box19567_15_gram39 : Tree 12 := .split 7 0x3240423191a4a174a04174314031 3 9 (187221046937459) box19567_15_gram40 box19567_15_gram43
private theorem box19567_15_gram39_checked : box19567_15_gram39.checkToFrom row19567Orientation.signs (fun _ => false) box19567_15_gram38_left = true :=
  Tree.checkToFrom_split_eq box19567_15_gram39_run box19567_15_gram39_left_eq box19567_15_gram39_right_eq box19567_15_gram40_checked box19567_15_gram43_checked

private def box19567_15_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_15_gram38_right.bind (run row19567Orientation.signs 32 0x42a774a672a676a4a26474a343a27642a34274323241423132a072302130321072a6a29676a4926474a32143a043704343a2a342a0424231403132a02130a29692642143a04343a2a342a0424231403132a02130a29692642153a04343a2a342a0424231403132a02130a29692642153a04343a2a0424231403132a02130a2969264a04343a2a0424231403132a0a2969264a04343a2a0424231403143a2a296926492a4a264a26363a9a39463944231))).map Grid.toRows)
private def box19567_15_gram46_run0 : Option (Grid 12) := box19567_15_gram46_run0Rows.map Grid.ofRows
private theorem box19567_15_gram46_run0_eq : (box19567_15_gram38_right.bind (run row19567Orientation.signs 32 0x42a774a672a676a4a26474a343a27642a34274323241423132a072302130321072a6a29676a4926474a32143a043704343a2a342a0424231403132a02130a29692642143a04343a2a342a0424231403132a02130a29692642153a04343a2a342a0424231403132a02130a29692642153a04343a2a0424231403132a02130a2969264a04343a2a0424231403132a0a2969264a04343a2a0424231403143a2a296926492a4a264a26363a9a39463944231)) = box19567_15_gram46_run0 := by decide +kernel

private def box19567_15_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_15_gram46_run0.bind (run row19567Orientation.signs 32 0x42a774a672a676a4a26474a343a27642a34274323241423132a072302130321072a6a29676a4926474a32143a043704343a2a342a0424231403132a02130a29692642143a04343a2a342a0424231403132a02130a29692642153a04343a2a342a0424231403132a02130a29692642153))).map Grid.toRows)
private def box19567_15_gram46_run32 : Option (Grid 12) := box19567_15_gram46_run32Rows.map Grid.ofRows
private theorem box19567_15_gram46_run32_eq : (box19567_15_gram46_run0.bind (run row19567Orientation.signs 32 0x42a774a672a676a4a26474a343a27642a34274323241423132a072302130321072a6a29676a4926474a32143a043704343a2a342a0424231403132a02130a29692642143a04343a2a342a0424231403132a02130a29692642153a04343a2a342a0424231403132a02130a29692642153)) = box19567_15_gram46_run32 := by decide +kernel

private def box19567_15_gram46_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_15_gram46_run32.bind (run row19567Orientation.signs 24 0x42a774a672a676a4a26474a343a27642a34274323241423132a072302130321072a6a29676a4926474a32143a0437043))).map Grid.toRows)
private def box19567_15_gram46_run64 : Option (Grid 12) := box19567_15_gram46_run64Rows.map Grid.ofRows
private theorem box19567_15_gram46_run64_eq : (box19567_15_gram46_run32.bind (run row19567Orientation.signs 24 0x42a774a672a676a4a26474a343a27642a34274323241423132a072302130321072a6a29676a4926474a32143a0437043)) = box19567_15_gram46_run64 := by decide +kernel

private theorem box19567_15_gram46_run : box19567_15_gram38_right.bind (run row19567Orientation.signs 88 0x42a774a672a676a4a26474a343a27642a34274323241423132a072302130321072a6a29676a4926474a32143a043704343a2a342a0424231403132a02130a29692642143a04343a2a342a0424231403132a02130a29692642153a04343a2a342a0424231403132a02130a29692642153a04343a2a0424231403132a02130a2969264a04343a2a0424231403132a0a2969264a04343a2a0424231403143a2a296926492a4a264a26363a9a39463944231) = box19567_15_gram46_run64 :=
  run_from_eq row19567Orientation.signs 32 56 0x42a774a672a676a4a26474a343a27642a34274323241423132a072302130321072a6a29676a4926474a32143a043704343a2a342a0424231403132a02130a29692642143a04343a2a342a0424231403132a02130a29692642153a04343a2a342a0424231403132a02130a29692642153a04343a2a0424231403132a02130a2969264a04343a2a0424231403132a0a2969264a04343a2a0424231403143a2a296926492a4a264a26363a9a39463944231 box19567_15_gram46_run0_eq (run_from_eq row19567Orientation.signs 32 24 0x42a774a672a676a4a26474a343a27642a34274323241423132a072302130321072a6a29676a4926474a32143a043704343a2a342a0424231403132a02130a29692642143a04343a2a342a0424231403132a02130a29692642153a04343a2a342a0424231403132a02130a29692642153 box19567_15_gram46_run32_eq (box19567_15_gram46_run64_eq))

def box19567_15_gram46 : Tree 12 := .close 88 0x42a774a672a676a4a26474a343a27642a34274323241423132a072302130321072a6a29676a4926474a32143a043704343a2a342a0424231403132a02130a29692642143a04343a2a342a0424231403132a02130a29692642153a04343a2a342a0424231403132a02130a29692642153a04343a2a0424231403132a02130a2969264a04343a2a0424231403132a0a2969264a04343a2a0424231403143a2a296926492a4a264a26363a9a39463944231
private theorem box19567_15_gram46_checked : box19567_15_gram46.checkToFrom row19567Orientation.signs (fun _ => false) box19567_15_gram38_right = true :=
  Tree.checkToFrom_close_eq box19567_15_gram46_run (by decide +kernel)

def box19567_15_gram38 : Tree 12 := .split 1 0x43a9 3 4 (154153742939012) box19567_15_gram39 box19567_15_gram46
private theorem box19567_15_gram38_checked : box19567_15_gram38.checkToFrom row19567Orientation.signs (fun _ => false) box19567_15_gram32_right = true :=
  Tree.checkToFrom_split_eq box19567_15_gram38_run box19567_15_gram38_left_eq box19567_15_gram38_right_eq box19567_15_gram39_checked box19567_15_gram46_checked

def box19567_15_gram32 : Tree 12 := .split 0 0x0 3 9 (164743236225479) box19567_15_gram33 box19567_15_gram38
private theorem box19567_15_gram32_checked : box19567_15_gram32.checkToFrom row19567Orientation.signs (fun _ => false) box19567_15_gram8_right = true :=
  Tree.checkToFrom_split_eq box19567_15_gram32_run box19567_15_gram32_left_eq box19567_15_gram32_right_eq box19567_15_gram33_checked box19567_15_gram38_checked

def box19567_15_gram8 : Tree 12 := .split 21 0x502121303210215321303210215321303210215321303210215321303210215321303210215321303210 3 4 (117282897398217) box19567_15_gram9 box19567_15_gram32
theorem box19567_15_gram8_checked : box19567_15_gram8.checkToFrom row19567Orientation.signs (fun _ => false) box19567_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box19567_15_gram8_run box19567_15_gram8_left_eq box19567_15_gram8_right_eq box19567_15_gram9_checked box19567_15_gram32_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
