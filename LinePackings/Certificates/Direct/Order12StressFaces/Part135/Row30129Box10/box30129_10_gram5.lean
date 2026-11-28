module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box10.Bounds

/-! # Gram checks for row 30129 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30129_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram4_left.bind (run row30129Orientation.signs 6 0x915454919154549142959154))).map Grid.toRows)
private def box30129_10_gram5_run0 : Option (Grid 12) := box30129_10_gram5_run0Rows.map Grid.ofRows
private theorem box30129_10_gram5_run0_eq : (box30129_10_gram4_left.bind (run row30129Orientation.signs 6 0x915454919154549142959154)) = box30129_10_gram5_run0 := by decide +kernel

private theorem box30129_10_gram5_run : box30129_10_gram4_left.bind (run row30129Orientation.signs 6 0x915454919154549142959154) = box30129_10_gram5_run0 :=
  box30129_10_gram5_run0_eq

private def box30129_10_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_10_gram5_run0 0 0 2 8 (-172140495013778) false).map Grid.toRows)
private def box30129_10_gram5_left : Option (Grid 12) := box30129_10_gram5_leftRows.map Grid.ofRows
private theorem box30129_10_gram5_left_eq : splitChild? row30129Orientation.signs box30129_10_gram5_run0 0 0 2 8 (-172140495013778) false = box30129_10_gram5_left := by decide +kernel

private def box30129_10_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_10_gram5_run0 0 0 2 8 (-172140495013778) true).map Grid.toRows)
private def box30129_10_gram5_right : Option (Grid 12) := box30129_10_gram5_rightRows.map Grid.ofRows
private theorem box30129_10_gram5_right_eq : splitChild? row30129Orientation.signs box30129_10_gram5_run0 0 0 2 8 (-172140495013778) true = box30129_10_gram5_right := by decide +kernel

private def box30129_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram5_left.bind (run row30129Orientation.signs 2 0xb4955491))).map Grid.toRows)
private def box30129_10_gram6_run0 : Option (Grid 12) := box30129_10_gram6_run0Rows.map Grid.ofRows
private theorem box30129_10_gram6_run0_eq : (box30129_10_gram5_left.bind (run row30129Orientation.signs 2 0xb4955491)) = box30129_10_gram6_run0 := by decide +kernel

private theorem box30129_10_gram6_run : box30129_10_gram5_left.bind (run row30129Orientation.signs 2 0xb4955491) = box30129_10_gram6_run0 :=
  box30129_10_gram6_run0_eq

private def box30129_10_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_10_gram6_run0 0 0 5 8 (-111676104192289) false).map Grid.toRows)
private def box30129_10_gram6_left : Option (Grid 12) := box30129_10_gram6_leftRows.map Grid.ofRows
private theorem box30129_10_gram6_left_eq : splitChild? row30129Orientation.signs box30129_10_gram6_run0 0 0 5 8 (-111676104192289) false = box30129_10_gram6_left := by decide +kernel

private def box30129_10_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_10_gram6_run0 0 0 5 8 (-111676104192289) true).map Grid.toRows)
private def box30129_10_gram6_right : Option (Grid 12) := box30129_10_gram6_rightRows.map Grid.ofRows
private theorem box30129_10_gram6_right_eq : splitChild? row30129Orientation.signs box30129_10_gram6_run0 0 0 5 8 (-111676104192289) true = box30129_10_gram6_right := by decide +kernel

private def box30129_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram6_left.bind (run row30129Orientation.signs 32 0x20616021217071206120721060547063406260a1a081508140815021612061baa6b564b5a1b581b521b572a5ba85a285b26576546054658286526152a0528052502185baa6b864b8a2b842b8b2a886b564b521b5ba85b26565828652504185ba21ba64b8a2b886b5a1b57195ba85a285b2657594b194658285ba74b986b5b7a5b495ba85b75465828652408185bab5a8ba85b485b18581548052))).map Grid.toRows)
private def box30129_10_gram7_run0 : Option (Grid 12) := box30129_10_gram7_run0Rows.map Grid.ofRows
private theorem box30129_10_gram7_run0_eq : (box30129_10_gram6_left.bind (run row30129Orientation.signs 32 0x20616021217071206120721060547063406260a1a081508140815021612061baa6b564b5a1b581b521b572a5ba85a285b26576546054658286526152a0528052502185baa6b864b8a2b842b8b2a886b564b521b5ba85b26565828652504185ba21ba64b8a2b886b5a1b57195ba85a285b2657594b194658285ba74b986b5b7a5b495ba85b75465828652408185bab5a8ba85b485b18581548052)) = box30129_10_gram7_run0 := by decide +kernel

private def box30129_10_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram7_run0.bind (run row30129Orientation.signs 32 0x20616021217071206120721060547063406260a1a081508140815021612061baa6b564b5a1b581b521b572a5ba85a285b26576546054658286526152a0528052502185baa6b864b8a2b842b8b2a886b564b521b5ba85b2656582))).map Grid.toRows)
private def box30129_10_gram7_run32 : Option (Grid 12) := box30129_10_gram7_run32Rows.map Grid.ofRows
private theorem box30129_10_gram7_run32_eq : (box30129_10_gram7_run0.bind (run row30129Orientation.signs 32 0x20616021217071206120721060547063406260a1a081508140815021612061baa6b564b5a1b581b521b572a5ba85a285b26576546054658286526152a0528052502185baa6b864b8a2b842b8b2a886b564b521b5ba85b2656582)) = box30129_10_gram7_run32 := by decide +kernel

private def box30129_10_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram7_run32.bind (run row30129Orientation.signs 13 0x20616021217071206120721060547063406260a1a08150814081))).map Grid.toRows)
private def box30129_10_gram7_run64 : Option (Grid 12) := box30129_10_gram7_run64Rows.map Grid.ofRows
private theorem box30129_10_gram7_run64_eq : (box30129_10_gram7_run32.bind (run row30129Orientation.signs 13 0x20616021217071206120721060547063406260a1a08150814081)) = box30129_10_gram7_run64 := by decide +kernel

private theorem box30129_10_gram7_run : box30129_10_gram6_left.bind (run row30129Orientation.signs 77 0x20616021217071206120721060547063406260a1a081508140815021612061baa6b564b5a1b581b521b572a5ba85a285b26576546054658286526152a0528052502185baa6b864b8a2b842b8b2a886b564b521b5ba85b26565828652504185ba21ba64b8a2b886b5a1b57195ba85a285b2657594b194658285ba74b986b5b7a5b495ba85b75465828652408185bab5a8ba85b485b18581548052) = box30129_10_gram7_run64 :=
  run_from_eq row30129Orientation.signs 32 45 0x20616021217071206120721060547063406260a1a081508140815021612061baa6b564b5a1b581b521b572a5ba85a285b26576546054658286526152a0528052502185baa6b864b8a2b842b8b2a886b564b521b5ba85b26565828652504185ba21ba64b8a2b886b5a1b57195ba85a285b2657594b194658285ba74b986b5b7a5b495ba85b75465828652408185bab5a8ba85b485b18581548052 box30129_10_gram7_run0_eq (run_from_eq row30129Orientation.signs 32 13 0x20616021217071206120721060547063406260a1a081508140815021612061baa6b564b5a1b581b521b572a5ba85a285b26576546054658286526152a0528052502185baa6b864b8a2b842b8b2a886b564b521b5ba85b2656582 box30129_10_gram7_run32_eq (box30129_10_gram7_run64_eq))

def box30129_10_gram7 : Tree 12 := .close 77 0x20616021217071206120721060547063406260a1a081508140815021612061baa6b564b5a1b581b521b572a5ba85a285b26576546054658286526152a0528052502185baa6b864b8a2b842b8b2a886b564b521b5ba85b26565828652504185ba21ba64b8a2b886b5a1b57195ba85a285b2657594b194658285ba74b986b5b7a5b495ba85b75465828652408185bab5a8ba85b485b18581548052
private theorem box30129_10_gram7_checked : box30129_10_gram7.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram6_left = true :=
  Tree.checkToFrom_close_eq box30129_10_gram7_run (by decide +kernel)

private def box30129_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram6_right.bind (run row30129Orientation.signs 4 0x6582865265828652))).map Grid.toRows)
private def box30129_10_gram8_run0 : Option (Grid 12) := box30129_10_gram8_run0Rows.map Grid.ofRows
private theorem box30129_10_gram8_run0_eq : (box30129_10_gram6_right.bind (run row30129Orientation.signs 4 0x6582865265828652)) = box30129_10_gram8_run0 := by decide +kernel

private theorem box30129_10_gram8_run : box30129_10_gram6_right.bind (run row30129Orientation.signs 4 0x6582865265828652) = box30129_10_gram8_run0 :=
  box30129_10_gram8_run0_eq

private def box30129_10_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_10_gram8_run0 0 0 2 8 (-189996086564276) false).map Grid.toRows)
private def box30129_10_gram8_left : Option (Grid 12) := box30129_10_gram8_leftRows.map Grid.ofRows
private theorem box30129_10_gram8_left_eq : splitChild? row30129Orientation.signs box30129_10_gram8_run0 0 0 2 8 (-189996086564276) false = box30129_10_gram8_left := by decide +kernel

private def box30129_10_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_10_gram8_run0 0 0 2 8 (-189996086564276) true).map Grid.toRows)
private def box30129_10_gram8_right : Option (Grid 12) := box30129_10_gram8_rightRows.map Grid.ofRows
private theorem box30129_10_gram8_right_eq : splitChild? row30129Orientation.signs box30129_10_gram8_run0 0 0 2 8 (-189996086564276) true = box30129_10_gram8_right := by decide +kernel

private def box30129_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram8_left.bind (run row30129Orientation.signs 23 0x86b56582b5628562865265b8b5a8b2a886b5a28565828562865286b565828562865286b56582865286b565828652))).map Grid.toRows)
private def box30129_10_gram9_run0 : Option (Grid 12) := box30129_10_gram9_run0Rows.map Grid.ofRows
private theorem box30129_10_gram9_run0_eq : (box30129_10_gram8_left.bind (run row30129Orientation.signs 23 0x86b56582b5628562865265b8b5a8b2a886b5a28565828562865286b565828562865286b56582865286b565828652)) = box30129_10_gram9_run0 := by decide +kernel

private theorem box30129_10_gram9_run : box30129_10_gram8_left.bind (run row30129Orientation.signs 23 0x86b56582b5628562865265b8b5a8b2a886b5a28565828562865286b565828562865286b56582865286b565828652) = box30129_10_gram9_run0 :=
  box30129_10_gram9_run0_eq

def box30129_10_gram9 : Tree 12 := .close 23 0x86b56582b5628562865265b8b5a8b2a886b5a28565828562865286b565828562865286b56582865286b565828652
private theorem box30129_10_gram9_checked : box30129_10_gram9.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram8_left = true :=
  Tree.checkToFrom_close_eq box30129_10_gram9_run (by decide +kernel)

private def box30129_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram8_right.bind (run row30129Orientation.signs 32 0x42a8b465a465a6b864b8a2b8648786b5a685b26575a481a48764765465828652614286b5a46575a421946582865242a886b5a6856582865286b56485a46565828652a6b864b886b5a685a6826582865286b5a2856582))).map Grid.toRows)
private def box30129_10_gram10_run0 : Option (Grid 12) := box30129_10_gram10_run0Rows.map Grid.ofRows
private theorem box30129_10_gram10_run0_eq : (box30129_10_gram8_right.bind (run row30129Orientation.signs 32 0x42a8b465a465a6b864b8a2b8648786b5a685b26575a481a48764765465828652614286b5a46575a421946582865242a886b5a6856582865286b56485a46565828652a6b864b886b5a685a6826582865286b5a2856582)) = box30129_10_gram10_run0 := by decide +kernel

private def box30129_10_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram10_run0.bind (run row30129Orientation.signs 11 0x42a8b465a465a6b864b8a2b8648786b5a685b26575a4))).map Grid.toRows)
private def box30129_10_gram10_run32 : Option (Grid 12) := box30129_10_gram10_run32Rows.map Grid.ofRows
private theorem box30129_10_gram10_run32_eq : (box30129_10_gram10_run0.bind (run row30129Orientation.signs 11 0x42a8b465a465a6b864b8a2b8648786b5a685b26575a4)) = box30129_10_gram10_run32 := by decide +kernel

private theorem box30129_10_gram10_run : box30129_10_gram8_right.bind (run row30129Orientation.signs 43 0x42a8b465a465a6b864b8a2b8648786b5a685b26575a481a48764765465828652614286b5a46575a421946582865242a886b5a6856582865286b56485a46565828652a6b864b886b5a685a6826582865286b5a2856582) = box30129_10_gram10_run32 :=
  run_from_eq row30129Orientation.signs 32 11 0x42a8b465a465a6b864b8a2b8648786b5a685b26575a481a48764765465828652614286b5a46575a421946582865242a886b5a6856582865286b56485a46565828652a6b864b886b5a685a6826582865286b5a2856582 box30129_10_gram10_run0_eq (box30129_10_gram10_run32_eq)

private def box30129_10_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_10_gram10_run32 0 0 5 8 (-98239223521090) false).map Grid.toRows)
private def box30129_10_gram10_left : Option (Grid 12) := box30129_10_gram10_leftRows.map Grid.ofRows
private theorem box30129_10_gram10_left_eq : splitChild? row30129Orientation.signs box30129_10_gram10_run32 0 0 5 8 (-98239223521090) false = box30129_10_gram10_left := by decide +kernel

private def box30129_10_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_10_gram10_run32 0 0 5 8 (-98239223521090) true).map Grid.toRows)
private def box30129_10_gram10_right : Option (Grid 12) := box30129_10_gram10_rightRows.map Grid.ofRows
private theorem box30129_10_gram10_right_eq : splitChild? row30129Orientation.signs box30129_10_gram10_run32 0 0 5 8 (-98239223521090) true = box30129_10_gram10_right := by decide +kernel

private def box30129_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram10_left.bind (run row30129Orientation.signs 32 0x6073608280526052764270a1a06150616051504161baa6b864b874a842a840a686b57195a6856485a465a16575a472a4b19460546073a092a6826582a062865261527642b491a48140816451905150415021a6b864b8a2b874a842a8b1a6b28686b572a5ba85a685a465a165816575a4b194a95421546073658286526152408161ba64b8b5a842a8b1a686b5ba85a685b485a485a285b1942194a07476546582865261528052))).map Grid.toRows)
private def box30129_10_gram11_run0 : Option (Grid 12) := box30129_10_gram11_run0Rows.map Grid.ofRows
private theorem box30129_10_gram11_run0_eq : (box30129_10_gram10_left.bind (run row30129Orientation.signs 32 0x6073608280526052764270a1a06150616051504161baa6b864b874a842a840a686b57195a6856485a465a16575a472a4b19460546073a092a6826582a062865261527642b491a48140816451905150415021a6b864b8a2b874a842a8b1a6b28686b572a5ba85a685a465a165816575a4b194a95421546073658286526152408161ba64b8b5a842a8b1a686b5ba85a685b485a485a285b1942194a07476546582865261528052)) = box30129_10_gram11_run0 := by decide +kernel

private def box30129_10_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram11_run0.bind (run row30129Orientation.signs 32 0x6073608280526052764270a1a06150616051504161baa6b864b874a842a840a686b57195a6856485a465a16575a472a4b19460546073a092a6826582a062865261527642b491a48140816451905150415021a6b864b8a2b874a842a8b1a6b28686b572a5ba85))).map Grid.toRows)
private def box30129_10_gram11_run32 : Option (Grid 12) := box30129_10_gram11_run32Rows.map Grid.ofRows
private theorem box30129_10_gram11_run32_eq : (box30129_10_gram11_run0.bind (run row30129Orientation.signs 32 0x6073608280526052764270a1a06150616051504161baa6b864b874a842a840a686b57195a6856485a465a16575a472a4b19460546073a092a6826582a062865261527642b491a48140816451905150415021a6b864b8a2b874a842a8b1a6b28686b572a5ba85)) = box30129_10_gram11_run32 := by decide +kernel

private def box30129_10_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram11_run32.bind (run row30129Orientation.signs 19 0x6073608280526052764270a1a06150616051504161baa6b864b874a842a840a686b57195a685))).map Grid.toRows)
private def box30129_10_gram11_run64 : Option (Grid 12) := box30129_10_gram11_run64Rows.map Grid.ofRows
private theorem box30129_10_gram11_run64_eq : (box30129_10_gram11_run32.bind (run row30129Orientation.signs 19 0x6073608280526052764270a1a06150616051504161baa6b864b874a842a840a686b57195a685)) = box30129_10_gram11_run64 := by decide +kernel

private theorem box30129_10_gram11_run : box30129_10_gram10_left.bind (run row30129Orientation.signs 83 0x6073608280526052764270a1a06150616051504161baa6b864b874a842a840a686b57195a6856485a465a16575a472a4b19460546073a092a6826582a062865261527642b491a48140816451905150415021a6b864b8a2b874a842a8b1a6b28686b572a5ba85a685a465a165816575a4b194a95421546073658286526152408161ba64b8b5a842a8b1a686b5ba85a685b485a485a285b1942194a07476546582865261528052) = box30129_10_gram11_run64 :=
  run_from_eq row30129Orientation.signs 32 51 0x6073608280526052764270a1a06150616051504161baa6b864b874a842a840a686b57195a6856485a465a16575a472a4b19460546073a092a6826582a062865261527642b491a48140816451905150415021a6b864b8a2b874a842a8b1a6b28686b572a5ba85a685a465a165816575a4b194a95421546073658286526152408161ba64b8b5a842a8b1a686b5ba85a685b485a485a285b1942194a07476546582865261528052 box30129_10_gram11_run0_eq (run_from_eq row30129Orientation.signs 32 19 0x6073608280526052764270a1a06150616051504161baa6b864b874a842a840a686b57195a6856485a465a16575a472a4b19460546073a092a6826582a062865261527642b491a48140816451905150415021a6b864b8a2b874a842a8b1a6b28686b572a5ba85 box30129_10_gram11_run32_eq (box30129_10_gram11_run64_eq))

def box30129_10_gram11 : Tree 12 := .close 83 0x6073608280526052764270a1a06150616051504161baa6b864b874a842a840a686b57195a6856485a465a16575a472a4b19460546073a092a6826582a062865261527642b491a48140816451905150415021a6b864b8a2b874a842a8b1a6b28686b572a5ba85a685a465a165816575a4b194a95421546073658286526152408161ba64b8b5a842a8b1a686b5ba85a685b485a485a285b1942194a07476546582865261528052
private theorem box30129_10_gram11_checked : box30129_10_gram11.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram10_left = true :=
  Tree.checkToFrom_close_eq box30129_10_gram11_run (by decide +kernel)

private def box30129_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram10_right.bind (run row30129Orientation.signs 3 0x865265b88652))).map Grid.toRows)
private def box30129_10_gram12_run0 : Option (Grid 12) := box30129_10_gram12_run0Rows.map Grid.ofRows
private theorem box30129_10_gram12_run0_eq : (box30129_10_gram10_right.bind (run row30129Orientation.signs 3 0x865265b88652)) = box30129_10_gram12_run0 := by decide +kernel

private theorem box30129_10_gram12_run : box30129_10_gram10_right.bind (run row30129Orientation.signs 3 0x865265b88652) = box30129_10_gram12_run0 :=
  box30129_10_gram12_run0_eq

def box30129_10_gram12 : Tree 12 := .close 3 0x865265b88652
private theorem box30129_10_gram12_checked : box30129_10_gram12.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram10_right = true :=
  Tree.checkToFrom_close_eq box30129_10_gram12_run (by decide +kernel)

def box30129_10_gram10 : Tree 12 := .split 43 0x42a8b465a465a6b864b8a2b8648786b5a685b26575a481a48764765465828652614286b5a46575a421946582865242a886b5a6856582865286b56485a46565828652a6b864b886b5a685a6826582865286b5a2856582 5 8 (-98239223521090) box30129_10_gram11 box30129_10_gram12
private theorem box30129_10_gram10_checked : box30129_10_gram10.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram8_right = true :=
  Tree.checkToFrom_split_eq box30129_10_gram10_run box30129_10_gram10_left_eq box30129_10_gram10_right_eq box30129_10_gram11_checked box30129_10_gram12_checked

def box30129_10_gram8 : Tree 12 := .split 4 0x6582865265828652 2 8 (-189996086564276) box30129_10_gram9 box30129_10_gram10
private theorem box30129_10_gram8_checked : box30129_10_gram8.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram6_right = true :=
  Tree.checkToFrom_split_eq box30129_10_gram8_run box30129_10_gram8_left_eq box30129_10_gram8_right_eq box30129_10_gram9_checked box30129_10_gram10_checked

def box30129_10_gram6 : Tree 12 := .split 2 0xb4955491 5 8 (-111676104192289) box30129_10_gram7 box30129_10_gram8
private theorem box30129_10_gram6_checked : box30129_10_gram6.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram5_left = true :=
  Tree.checkToFrom_split_eq box30129_10_gram6_run box30129_10_gram6_left_eq box30129_10_gram6_right_eq box30129_10_gram7_checked box30129_10_gram8_checked

private def box30129_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram5_right.bind (run row30129Orientation.signs 14 0x549171959854915454917594b1949154549191545491b49591545491))).map Grid.toRows)
private def box30129_10_gram13_run0 : Option (Grid 12) := box30129_10_gram13_run0Rows.map Grid.ofRows
private theorem box30129_10_gram13_run0_eq : (box30129_10_gram5_right.bind (run row30129Orientation.signs 14 0x549171959854915454917594b1949154549191545491b49591545491)) = box30129_10_gram13_run0 := by decide +kernel

private theorem box30129_10_gram13_run : box30129_10_gram5_right.bind (run row30129Orientation.signs 14 0x549171959854915454917594b1949154549191545491b49591545491) = box30129_10_gram13_run0 :=
  box30129_10_gram13_run0_eq

private def box30129_10_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_10_gram13_run0 0 0 5 8 (-111676104192289) false).map Grid.toRows)
private def box30129_10_gram13_left : Option (Grid 12) := box30129_10_gram13_leftRows.map Grid.ofRows
private theorem box30129_10_gram13_left_eq : splitChild? row30129Orientation.signs box30129_10_gram13_run0 0 0 5 8 (-111676104192289) false = box30129_10_gram13_left := by decide +kernel

private def box30129_10_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_10_gram13_run0 0 0 5 8 (-111676104192289) true).map Grid.toRows)
private def box30129_10_gram13_right : Option (Grid 12) := box30129_10_gram13_rightRows.map Grid.ofRows
private theorem box30129_10_gram13_right_eq : splitChild? row30129Orientation.signs box30129_10_gram13_run0 0 0 5 8 (-111676104192289) true = box30129_10_gram13_right := by decide +kernel

private def box30129_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram13_left.bind (run row30129Orientation.signs 32 0x20616021217071206120721061b521b5b265725460546073706360527642654250b16451504142b864b5b265726476547254b06240626152654260326451b251321042b864b521b572a5b265615265426451b251317061ba42b864b5a1b57195ba85b2657594b194b25421546152a642654285ba74b964b842b8a6b586b564b5b7a5b495ba85a285b2652194b754b254658285baa4b864b842b8b5a8b2a886b5b2a5ba85b485a285b185))).map Grid.toRows)
private def box30129_10_gram14_run0 : Option (Grid 12) := box30129_10_gram14_run0Rows.map Grid.ofRows
private theorem box30129_10_gram14_run0_eq : (box30129_10_gram13_left.bind (run row30129Orientation.signs 32 0x20616021217071206120721061b521b5b265725460546073706360527642654250b16451504142b864b5b265726476547254b06240626152654260326451b251321042b864b521b572a5b265615265426451b251317061ba42b864b5a1b57195ba85b2657594b194b25421546152a642654285ba74b964b842b8a6b586b564b5b7a5b495ba85a285b2652194b754b254658285baa4b864b842b8b5a8b2a886b5b2a5ba85b485a285b185)) = box30129_10_gram14_run0 := by decide +kernel

private def box30129_10_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram14_run0.bind (run row30129Orientation.signs 32 0x20616021217071206120721061b521b5b265725460546073706360527642654250b16451504142b864b5b265726476547254b06240626152654260326451b251321042b864b521b572a5b265615265426451b251317061ba42b864b5a1b57195ba85b2657594b194b254))).map Grid.toRows)
private def box30129_10_gram14_run32 : Option (Grid 12) := box30129_10_gram14_run32Rows.map Grid.ofRows
private theorem box30129_10_gram14_run32_eq : (box30129_10_gram14_run0.bind (run row30129Orientation.signs 32 0x20616021217071206120721061b521b5b265725460546073706360527642654250b16451504142b864b5b265726476547254b06240626152654260326451b251321042b864b521b572a5b265615265426451b251317061ba42b864b5a1b57195ba85b2657594b194b254)) = box30129_10_gram14_run32 := by decide +kernel

private def box30129_10_gram14_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram14_run32.bind (run row30129Orientation.signs 21 0x20616021217071206120721061b521b5b265725460546073706360527642654250b16451504142b864b5))).map Grid.toRows)
private def box30129_10_gram14_run64 : Option (Grid 12) := box30129_10_gram14_run64Rows.map Grid.ofRows
private theorem box30129_10_gram14_run64_eq : (box30129_10_gram14_run32.bind (run row30129Orientation.signs 21 0x20616021217071206120721061b521b5b265725460546073706360527642654250b16451504142b864b5)) = box30129_10_gram14_run64 := by decide +kernel

private theorem box30129_10_gram14_run : box30129_10_gram13_left.bind (run row30129Orientation.signs 85 0x20616021217071206120721061b521b5b265725460546073706360527642654250b16451504142b864b5b265726476547254b06240626152654260326451b251321042b864b521b572a5b265615265426451b251317061ba42b864b5a1b57195ba85b2657594b194b25421546152a642654285ba74b964b842b8a6b586b564b5b7a5b495ba85a285b2652194b754b254658285baa4b864b842b8b5a8b2a886b5b2a5ba85b485a285b185) = box30129_10_gram14_run64 :=
  run_from_eq row30129Orientation.signs 32 53 0x20616021217071206120721061b521b5b265725460546073706360527642654250b16451504142b864b5b265726476547254b06240626152654260326451b251321042b864b521b572a5b265615265426451b251317061ba42b864b5a1b57195ba85b2657594b194b25421546152a642654285ba74b964b842b8a6b586b564b5b7a5b495ba85a285b2652194b754b254658285baa4b864b842b8b5a8b2a886b5b2a5ba85b485a285b185 box30129_10_gram14_run0_eq (run_from_eq row30129Orientation.signs 32 21 0x20616021217071206120721061b521b5b265725460546073706360527642654250b16451504142b864b5b265726476547254b06240626152654260326451b251321042b864b521b572a5b265615265426451b251317061ba42b864b5a1b57195ba85b2657594b194b254 box30129_10_gram14_run32_eq (box30129_10_gram14_run64_eq))

def box30129_10_gram14 : Tree 12 := .close 85 0x20616021217071206120721061b521b5b265725460546073706360527642654250b16451504142b864b5b265726476547254b06240626152654260326451b251321042b864b521b572a5b265615265426451b251317061ba42b864b5a1b57195ba85b2657594b194b25421546152a642654285ba74b964b842b8a6b586b564b5b7a5b495ba85a285b2652194b754b254658285baa4b864b842b8b5a8b2a886b5b2a5ba85b485a285b185
private theorem box30129_10_gram14_checked : box30129_10_gram14.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram13_left = true :=
  Tree.checkToFrom_close_eq box30129_10_gram14_run (by decide +kernel)

private def box30129_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram13_right.bind (run row30129Orientation.signs 8 0x64b842b8ba85b285b185b26565828652))).map Grid.toRows)
private def box30129_10_gram15_run0 : Option (Grid 12) := box30129_10_gram15_run0Rows.map Grid.ofRows
private theorem box30129_10_gram15_run0_eq : (box30129_10_gram13_right.bind (run row30129Orientation.signs 8 0x64b842b8ba85b285b185b26565828652)) = box30129_10_gram15_run0 := by decide +kernel

private theorem box30129_10_gram15_run : box30129_10_gram13_right.bind (run row30129Orientation.signs 8 0x64b842b8ba85b285b185b26565828652) = box30129_10_gram15_run0 :=
  box30129_10_gram15_run0_eq

private def box30129_10_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_10_gram15_run0 0 0 2 8 (-154284903463280) false).map Grid.toRows)
private def box30129_10_gram15_left : Option (Grid 12) := box30129_10_gram15_leftRows.map Grid.ofRows
private theorem box30129_10_gram15_left_eq : splitChild? row30129Orientation.signs box30129_10_gram15_run0 0 0 2 8 (-154284903463280) false = box30129_10_gram15_left := by decide +kernel

private def box30129_10_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_10_gram15_run0 0 0 2 8 (-154284903463280) true).map Grid.toRows)
private def box30129_10_gram15_right : Option (Grid 12) := box30129_10_gram15_rightRows.map Grid.ofRows
private theorem box30129_10_gram15_right_eq : splitChild? row30129Orientation.signs box30129_10_gram15_run0 0 0 2 8 (-154284903463280) true = box30129_10_gram15_right := by decide +kernel

private def box30129_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram15_left.bind (run row30129Orientation.signs 32 0x742121707120721042b87195b465b265725470637542645161207210215460547063406250424081504142b864b5b465765472546054658240628152805240816451502121546054607340628152615280525041502142b886b564b5b46576542154605460736582865250424081645142b886b564b5b46572647654658281526152805264514051502161baa6b886b564b56485b2652154a682658286526152614286b564b521946582b2a886b5a285428565828652))).map Grid.toRows)
private def box30129_10_gram16_run0 : Option (Grid 12) := box30129_10_gram16_run0Rows.map Grid.ofRows
private theorem box30129_10_gram16_run0_eq : (box30129_10_gram15_left.bind (run row30129Orientation.signs 32 0x742121707120721042b87195b465b265725470637542645161207210215460547063406250424081504142b864b5b465765472546054658240628152805240816451502121546054607340628152615280525041502142b886b564b5b46576542154605460736582865250424081645142b886b564b5b46572647654658281526152805264514051502161baa6b886b564b56485b2652154a682658286526152614286b564b521946582b2a886b5a285428565828652)) = box30129_10_gram16_run0 := by decide +kernel

private def box30129_10_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram16_run0.bind (run row30129Orientation.signs 32 0x742121707120721042b87195b465b265725470637542645161207210215460547063406250424081504142b864b5b465765472546054658240628152805240816451502121546054607340628152615280525041502142b886b564b5b46576542154605460736582865250424081645142b886b564b5))).map Grid.toRows)
private def box30129_10_gram16_run32 : Option (Grid 12) := box30129_10_gram16_run32Rows.map Grid.ofRows
private theorem box30129_10_gram16_run32_eq : (box30129_10_gram16_run0.bind (run row30129Orientation.signs 32 0x742121707120721042b87195b465b265725470637542645161207210215460547063406250424081504142b864b5b465765472546054658240628152805240816451502121546054607340628152615280525041502142b886b564b5b46576542154605460736582865250424081645142b886b564b5)) = box30129_10_gram16_run32 := by decide +kernel

private def box30129_10_gram16_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram16_run32.bind (run row30129Orientation.signs 27 0x742121707120721042b87195b465b265725470637542645161207210215460547063406250424081504142b864b5b465765472546054))).map Grid.toRows)
private def box30129_10_gram16_run64 : Option (Grid 12) := box30129_10_gram16_run64Rows.map Grid.ofRows
private theorem box30129_10_gram16_run64_eq : (box30129_10_gram16_run32.bind (run row30129Orientation.signs 27 0x742121707120721042b87195b465b265725470637542645161207210215460547063406250424081504142b864b5b465765472546054)) = box30129_10_gram16_run64 := by decide +kernel

private theorem box30129_10_gram16_run : box30129_10_gram15_left.bind (run row30129Orientation.signs 91 0x742121707120721042b87195b465b265725470637542645161207210215460547063406250424081504142b864b5b465765472546054658240628152805240816451502121546054607340628152615280525041502142b886b564b5b46576542154605460736582865250424081645142b886b564b5b46572647654658281526152805264514051502161baa6b886b564b56485b2652154a682658286526152614286b564b521946582b2a886b5a285428565828652) = box30129_10_gram16_run64 :=
  run_from_eq row30129Orientation.signs 32 59 0x742121707120721042b87195b465b265725470637542645161207210215460547063406250424081504142b864b5b465765472546054658240628152805240816451502121546054607340628152615280525041502142b886b564b5b46576542154605460736582865250424081645142b886b564b5b46572647654658281526152805264514051502161baa6b886b564b56485b2652154a682658286526152614286b564b521946582b2a886b5a285428565828652 box30129_10_gram16_run0_eq (run_from_eq row30129Orientation.signs 32 27 0x742121707120721042b87195b465b265725470637542645161207210215460547063406250424081504142b864b5b465765472546054658240628152805240816451502121546054607340628152615280525041502142b886b564b5b46576542154605460736582865250424081645142b886b564b5 box30129_10_gram16_run32_eq (box30129_10_gram16_run64_eq))

def box30129_10_gram16 : Tree 12 := .close 91 0x742121707120721042b87195b465b265725470637542645161207210215460547063406250424081504142b864b5b465765472546054658240628152805240816451502121546054607340628152615280525041502142b886b564b5b46576542154605460736582865250424081645142b886b564b5b46572647654658281526152805264514051502161baa6b886b564b56485b2652154a682658286526152614286b564b521946582b2a886b5a285428565828652
private theorem box30129_10_gram16_checked : box30129_10_gram16.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram15_left = true :=
  Tree.checkToFrom_close_eq box30129_10_gram16_run (by decide +kernel)

private def box30129_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram15_right.bind (run row30129Orientation.signs 32 0x741070b9b0654065b754b0546054607370637642504240719041704150416450712072107254605470636582b062406260527642504240715021721064b842b8b49886b564b5b265b294219492547254706365824062b05260529842502164b842b8b49886b564b5b265b2947654925421546582984242b8b49886b564b56485b265b294219492546582984242b8b2a886b572a5a285b2656582))).map Grid.toRows)
private def box30129_10_gram17_run0 : Option (Grid 12) := box30129_10_gram17_run0Rows.map Grid.ofRows
private theorem box30129_10_gram17_run0_eq : (box30129_10_gram15_right.bind (run row30129Orientation.signs 32 0x741070b9b0654065b754b0546054607370637642504240719041704150416450712072107254605470636582b062406260527642504240715021721064b842b8b49886b564b5b265b294219492547254706365824062b05260529842502164b842b8b49886b564b5b265b2947654925421546582984242b8b49886b564b56485b265b294219492546582984242b8b2a886b572a5a285b2656582)) = box30129_10_gram17_run0 := by decide +kernel

private def box30129_10_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram17_run0.bind (run row30129Orientation.signs 32 0x741070b9b0654065b754b0546054607370637642504240719041704150416450712072107254605470636582b062406260527642504240715021721064b842b8b49886b564b5b265b294219492547254706365824062b0526052))).map Grid.toRows)
private def box30129_10_gram17_run32 : Option (Grid 12) := box30129_10_gram17_run32Rows.map Grid.ofRows
private theorem box30129_10_gram17_run32_eq : (box30129_10_gram17_run0.bind (run row30129Orientation.signs 32 0x741070b9b0654065b754b0546054607370637642504240719041704150416450712072107254605470636582b062406260527642504240715021721064b842b8b49886b564b5b265b294219492547254706365824062b0526052)) = box30129_10_gram17_run32 := by decide +kernel

private def box30129_10_gram17_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram17_run32.bind (run row30129Orientation.signs 13 0x741070b9b0654065b754b0546054607370637642504240719041))).map Grid.toRows)
private def box30129_10_gram17_run64 : Option (Grid 12) := box30129_10_gram17_run64Rows.map Grid.ofRows
private theorem box30129_10_gram17_run64_eq : (box30129_10_gram17_run32.bind (run row30129Orientation.signs 13 0x741070b9b0654065b754b0546054607370637642504240719041)) = box30129_10_gram17_run64 := by decide +kernel

private theorem box30129_10_gram17_run : box30129_10_gram15_right.bind (run row30129Orientation.signs 77 0x741070b9b0654065b754b0546054607370637642504240719041704150416450712072107254605470636582b062406260527642504240715021721064b842b8b49886b564b5b265b294219492547254706365824062b05260529842502164b842b8b49886b564b5b265b2947654925421546582984242b8b49886b564b56485b265b294219492546582984242b8b2a886b572a5a285b2656582) = box30129_10_gram17_run64 :=
  run_from_eq row30129Orientation.signs 32 45 0x741070b9b0654065b754b0546054607370637642504240719041704150416450712072107254605470636582b062406260527642504240715021721064b842b8b49886b564b5b265b294219492547254706365824062b05260529842502164b842b8b49886b564b5b265b2947654925421546582984242b8b49886b564b56485b265b294219492546582984242b8b2a886b572a5a285b2656582 box30129_10_gram17_run0_eq (run_from_eq row30129Orientation.signs 32 13 0x741070b9b0654065b754b0546054607370637642504240719041704150416450712072107254605470636582b062406260527642504240715021721064b842b8b49886b564b5b265b294219492547254706365824062b0526052 box30129_10_gram17_run32_eq (box30129_10_gram17_run64_eq))

def box30129_10_gram17 : Tree 12 := .close 77 0x741070b9b0654065b754b0546054607370637642504240719041704150416450712072107254605470636582b062406260527642504240715021721064b842b8b49886b564b5b265b294219492547254706365824062b05260529842502164b842b8b49886b564b5b265b2947654925421546582984242b8b49886b564b56485b265b294219492546582984242b8b2a886b572a5a285b2656582
private theorem box30129_10_gram17_checked : box30129_10_gram17.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram15_right = true :=
  Tree.checkToFrom_close_eq box30129_10_gram17_run (by decide +kernel)

def box30129_10_gram15 : Tree 12 := .split 8 0x64b842b8ba85b285b185b26565828652 2 8 (-154284903463280) box30129_10_gram16 box30129_10_gram17
private theorem box30129_10_gram15_checked : box30129_10_gram15.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram13_right = true :=
  Tree.checkToFrom_split_eq box30129_10_gram15_run box30129_10_gram15_left_eq box30129_10_gram15_right_eq box30129_10_gram16_checked box30129_10_gram17_checked

def box30129_10_gram13 : Tree 12 := .split 14 0x549171959854915454917594b1949154549191545491b49591545491 5 8 (-111676104192289) box30129_10_gram14 box30129_10_gram15
private theorem box30129_10_gram13_checked : box30129_10_gram13.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram5_right = true :=
  Tree.checkToFrom_split_eq box30129_10_gram13_run box30129_10_gram13_left_eq box30129_10_gram13_right_eq box30129_10_gram14_checked box30129_10_gram15_checked

def box30129_10_gram5 : Tree 12 := .split 6 0x915454919154549142959154 2 8 (-172140495013778) box30129_10_gram6 box30129_10_gram13
theorem box30129_10_gram5_checked : box30129_10_gram5.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram4_left = true :=
  Tree.checkToFrom_split_eq box30129_10_gram5_run box30129_10_gram5_left_eq box30129_10_gram5_right_eq box30129_10_gram6_checked box30129_10_gram13_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
