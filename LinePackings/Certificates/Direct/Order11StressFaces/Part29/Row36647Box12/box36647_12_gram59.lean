module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box12.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box12.Bounds

/-! # Gram checks for row 36647 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_12_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram58_left.bind (run row36647Orientation.signs 3 0xa26521656152))).map Grid.toRows)
private def box36647_12_gram59_run0 : Option (Grid 11) := box36647_12_gram59_run0Rows.map Grid.ofRows
private theorem box36647_12_gram59_run0_eq : (box36647_12_gram58_left.bind (run row36647Orientation.signs 3 0xa26521656152)) = box36647_12_gram59_run0 := by decide +kernel

private theorem box36647_12_gram59_run : box36647_12_gram58_left.bind (run row36647Orientation.signs 3 0xa26521656152) = box36647_12_gram59_run0 :=
  box36647_12_gram59_run0_eq

private def box36647_12_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram59_run0 0 0 4 5 (38253123114217) false).map Grid.toRows)
private def box36647_12_gram59_left : Option (Grid 11) := box36647_12_gram59_leftRows.map Grid.ofRows
private theorem box36647_12_gram59_left_eq : splitChild? row36647Orientation.signs box36647_12_gram59_run0 0 0 4 5 (38253123114217) false = box36647_12_gram59_left := by decide +kernel

private def box36647_12_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram59_run0 0 0 4 5 (38253123114217) true).map Grid.toRows)
private def box36647_12_gram59_right : Option (Grid 11) := box36647_12_gram59_rightRows.map Grid.ofRows
private theorem box36647_12_gram59_right_eq : splitChild? row36647Orientation.signs box36647_12_gram59_run0 0 0 4 5 (38253123114217) true = box36647_12_gram59_right := by decide +kernel

private def box36647_12_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram59_left.bind (run row36647Orientation.signs 1 0x4251))).map Grid.toRows)
private def box36647_12_gram60_run0 : Option (Grid 11) := box36647_12_gram60_run0Rows.map Grid.ofRows
private theorem box36647_12_gram60_run0_eq : (box36647_12_gram59_left.bind (run row36647Orientation.signs 1 0x4251)) = box36647_12_gram60_run0 := by decide +kernel

private theorem box36647_12_gram60_run : box36647_12_gram59_left.bind (run row36647Orientation.signs 1 0x4251) = box36647_12_gram60_run0 :=
  box36647_12_gram60_run0_eq

private def box36647_12_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram60_run0 0 0 4 6 (-187378836967209) false).map Grid.toRows)
private def box36647_12_gram60_left : Option (Grid 11) := box36647_12_gram60_leftRows.map Grid.ofRows
private theorem box36647_12_gram60_left_eq : splitChild? row36647Orientation.signs box36647_12_gram60_run0 0 0 4 6 (-187378836967209) false = box36647_12_gram60_left := by decide +kernel

private def box36647_12_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram60_run0 0 0 4 6 (-187378836967209) true).map Grid.toRows)
private def box36647_12_gram60_right : Option (Grid 11) := box36647_12_gram60_rightRows.map Grid.ofRows
private theorem box36647_12_gram60_right_eq : splitChild? row36647Orientation.signs box36647_12_gram60_run0 0 0 4 6 (-187378836967209) true = box36647_12_gram60_right := by decide +kernel

private def box36647_12_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram60_left.bind (run row36647Orientation.signs 8 0x85a686547254749285a686547254749285a686547254749285a6865485a68654725474928564925485a67495426586949564))).map Grid.toRows)
private def box36647_12_gram61_run0 : Option (Grid 11) := box36647_12_gram61_run0Rows.map Grid.ofRows
private theorem box36647_12_gram61_run0_eq : (box36647_12_gram60_left.bind (run row36647Orientation.signs 8 0x85a686547254749285a686547254749285a686547254749285a6865485a68654725474928564925485a67495426586949564)) = box36647_12_gram61_run0 := by decide +kernel

private def box36647_12_gram61_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram61_run0.bind (run row36647Orientation.signs 8 0x85a686547254749285a686547254749285a686547254749285a6865485a686547254))).map Grid.toRows)
private def box36647_12_gram61_run8 : Option (Grid 11) := box36647_12_gram61_run8Rows.map Grid.ofRows
private theorem box36647_12_gram61_run8_eq : (box36647_12_gram61_run0.bind (run row36647Orientation.signs 8 0x85a686547254749285a686547254749285a686547254749285a6865485a686547254)) = box36647_12_gram61_run8 := by decide +kernel

private def box36647_12_gram61_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram61_run8.bind (run row36647Orientation.signs 8 0x85a686547254749285a686547254749285a6))).map Grid.toRows)
private def box36647_12_gram61_run16 : Option (Grid 11) := box36647_12_gram61_run16Rows.map Grid.ofRows
private theorem box36647_12_gram61_run16_eq : (box36647_12_gram61_run8.bind (run row36647Orientation.signs 8 0x85a686547254749285a686547254749285a6)) = box36647_12_gram61_run16 := by decide +kernel

private def box36647_12_gram61_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram61_run16.bind (run row36647Orientation.signs 1 0x85a6))).map Grid.toRows)
private def box36647_12_gram61_run24 : Option (Grid 11) := box36647_12_gram61_run24Rows.map Grid.ofRows
private theorem box36647_12_gram61_run24_eq : (box36647_12_gram61_run16.bind (run row36647Orientation.signs 1 0x85a6)) = box36647_12_gram61_run24 := by decide +kernel

private theorem box36647_12_gram61_run : box36647_12_gram60_left.bind (run row36647Orientation.signs 25 0x85a686547254749285a686547254749285a686547254749285a6865485a68654725474928564925485a67495426586949564) = box36647_12_gram61_run24 :=
  run_from_eq row36647Orientation.signs 8 17 0x85a686547254749285a686547254749285a686547254749285a6865485a68654725474928564925485a67495426586949564 box36647_12_gram61_run0_eq (run_from_eq row36647Orientation.signs 8 9 0x85a686547254749285a686547254749285a686547254749285a6865485a686547254 box36647_12_gram61_run8_eq (run_from_eq row36647Orientation.signs 8 1 0x85a686547254749285a686547254749285a6 box36647_12_gram61_run16_eq (box36647_12_gram61_run24_eq)))

private def box36647_12_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram61_run24 0 0 5 6 (63107408756382) false).map Grid.toRows)
private def box36647_12_gram61_left : Option (Grid 11) := box36647_12_gram61_leftRows.map Grid.ofRows
private theorem box36647_12_gram61_left_eq : splitChild? row36647Orientation.signs box36647_12_gram61_run24 0 0 5 6 (63107408756382) false = box36647_12_gram61_left := by decide +kernel

private def box36647_12_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram61_run24 0 0 5 6 (63107408756382) true).map Grid.toRows)
private def box36647_12_gram61_right : Option (Grid 11) := box36647_12_gram61_rightRows.map Grid.ofRows
private theorem box36647_12_gram61_right_eq : splitChild? row36647Orientation.signs box36647_12_gram61_run24 0 0 5 6 (63107408756382) true = box36647_12_gram61_right := by decide +kernel

private def box36647_12_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram61_left.bind (run row36647Orientation.signs 8 0x7210725471547083879274928092904192a682a6a986a984986486547254915474924051502185a6a465a26542652165956486546154))).map Grid.toRows)
private def box36647_12_gram62_run0 : Option (Grid 11) := box36647_12_gram62_run0Rows.map Grid.ofRows
private theorem box36647_12_gram62_run0_eq : (box36647_12_gram61_left.bind (run row36647Orientation.signs 8 0x7210725471547083879274928092904192a682a6a986a984986486547254915474924051502185a6a465a26542652165956486546154)) = box36647_12_gram62_run0 := by decide +kernel

private def box36647_12_gram62_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram62_run0.bind (run row36647Orientation.signs 8 0x7210725471547083879274928092904192a682a6a986a9849864865472549154749240515021))).map Grid.toRows)
private def box36647_12_gram62_run8 : Option (Grid 11) := box36647_12_gram62_run8Rows.map Grid.ofRows
private theorem box36647_12_gram62_run8_eq : (box36647_12_gram62_run0.bind (run row36647Orientation.signs 8 0x7210725471547083879274928092904192a682a6a986a9849864865472549154749240515021)) = box36647_12_gram62_run8 := by decide +kernel

private def box36647_12_gram62_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram62_run8.bind (run row36647Orientation.signs 8 0x7210725471547083879274928092904192a682a6a986))).map Grid.toRows)
private def box36647_12_gram62_run16 : Option (Grid 11) := box36647_12_gram62_run16Rows.map Grid.ofRows
private theorem box36647_12_gram62_run16_eq : (box36647_12_gram62_run8.bind (run row36647Orientation.signs 8 0x7210725471547083879274928092904192a682a6a986)) = box36647_12_gram62_run16 := by decide +kernel

private def box36647_12_gram62_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram62_run16.bind (run row36647Orientation.signs 3 0x721072547154))).map Grid.toRows)
private def box36647_12_gram62_run24 : Option (Grid 11) := box36647_12_gram62_run24Rows.map Grid.ofRows
private theorem box36647_12_gram62_run24_eq : (box36647_12_gram62_run16.bind (run row36647Orientation.signs 3 0x721072547154)) = box36647_12_gram62_run24 := by decide +kernel

private theorem box36647_12_gram62_run : box36647_12_gram61_left.bind (run row36647Orientation.signs 27 0x7210725471547083879274928092904192a682a6a986a984986486547254915474924051502185a6a465a26542652165956486546154) = box36647_12_gram62_run24 :=
  run_from_eq row36647Orientation.signs 8 19 0x7210725471547083879274928092904192a682a6a986a984986486547254915474924051502185a6a465a26542652165956486546154 box36647_12_gram62_run0_eq (run_from_eq row36647Orientation.signs 8 11 0x7210725471547083879274928092904192a682a6a986a9849864865472549154749240515021 box36647_12_gram62_run8_eq (run_from_eq row36647Orientation.signs 8 3 0x7210725471547083879274928092904192a682a6a986 box36647_12_gram62_run16_eq (box36647_12_gram62_run24_eq)))

def box36647_12_gram62 : Tree 11 := .close 27 0x7210725471547083879274928092904192a682a6a986a984986486547254915474924051502185a6a465a26542652165956486546154
private theorem box36647_12_gram62_checked : box36647_12_gram62.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram61_left = true :=
  Tree.checkToFrom_close_eq box36647_12_gram62_run (by decide +kernel)

private def box36647_12_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram61_right.bind (run row36647Orientation.signs 8 0x543131205397438595745374327472547492938243824372327043a8a49885a692a682a6a986a984986486547254749270424051502185a6a465a265426521658654725461547492))).map Grid.toRows)
private def box36647_12_gram63_run0 : Option (Grid 11) := box36647_12_gram63_run0Rows.map Grid.ofRows
private theorem box36647_12_gram63_run0_eq : (box36647_12_gram61_right.bind (run row36647Orientation.signs 8 0x543131205397438595745374327472547492938243824372327043a8a49885a692a682a6a986a984986486547254749270424051502185a6a465a265426521658654725461547492)) = box36647_12_gram63_run0 := by decide +kernel

private def box36647_12_gram63_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram63_run0.bind (run row36647Orientation.signs 8 0x543131205397438595745374327472547492938243824372327043a8a49885a692a682a6a986a984986486547254749270424051502185a6))).map Grid.toRows)
private def box36647_12_gram63_run8 : Option (Grid 11) := box36647_12_gram63_run8Rows.map Grid.ofRows
private theorem box36647_12_gram63_run8_eq : (box36647_12_gram63_run0.bind (run row36647Orientation.signs 8 0x543131205397438595745374327472547492938243824372327043a8a49885a692a682a6a986a984986486547254749270424051502185a6)) = box36647_12_gram63_run8 := by decide +kernel

private def box36647_12_gram63_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram63_run8.bind (run row36647Orientation.signs 8 0x543131205397438595745374327472547492938243824372327043a8a49885a692a682a6a986a984))).map Grid.toRows)
private def box36647_12_gram63_run16 : Option (Grid 11) := box36647_12_gram63_run16Rows.map Grid.ofRows
private theorem box36647_12_gram63_run16_eq : (box36647_12_gram63_run8.bind (run row36647Orientation.signs 8 0x543131205397438595745374327472547492938243824372327043a8a49885a692a682a6a986a984)) = box36647_12_gram63_run16 := by decide +kernel

private def box36647_12_gram63_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram63_run16.bind (run row36647Orientation.signs 8 0x543131205397438595745374327472547492938243824372))).map Grid.toRows)
private def box36647_12_gram63_run24 : Option (Grid 11) := box36647_12_gram63_run24Rows.map Grid.ofRows
private theorem box36647_12_gram63_run24_eq : (box36647_12_gram63_run16.bind (run row36647Orientation.signs 8 0x543131205397438595745374327472547492938243824372)) = box36647_12_gram63_run24 := by decide +kernel

private def box36647_12_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram63_run24.bind (run row36647Orientation.signs 4 0x5431312053974385))).map Grid.toRows)
private def box36647_12_gram63_run32 : Option (Grid 11) := box36647_12_gram63_run32Rows.map Grid.ofRows
private theorem box36647_12_gram63_run32_eq : (box36647_12_gram63_run24.bind (run row36647Orientation.signs 4 0x5431312053974385)) = box36647_12_gram63_run32 := by decide +kernel

private theorem box36647_12_gram63_run : box36647_12_gram61_right.bind (run row36647Orientation.signs 36 0x543131205397438595745374327472547492938243824372327043a8a49885a692a682a6a986a984986486547254749270424051502185a6a465a265426521658654725461547492) = box36647_12_gram63_run32 :=
  run_from_eq row36647Orientation.signs 8 28 0x543131205397438595745374327472547492938243824372327043a8a49885a692a682a6a986a984986486547254749270424051502185a6a465a265426521658654725461547492 box36647_12_gram63_run0_eq (run_from_eq row36647Orientation.signs 8 20 0x543131205397438595745374327472547492938243824372327043a8a49885a692a682a6a986a984986486547254749270424051502185a6 box36647_12_gram63_run8_eq (run_from_eq row36647Orientation.signs 8 12 0x543131205397438595745374327472547492938243824372327043a8a49885a692a682a6a986a984 box36647_12_gram63_run16_eq (run_from_eq row36647Orientation.signs 8 4 0x543131205397438595745374327472547492938243824372 box36647_12_gram63_run24_eq (box36647_12_gram63_run32_eq))))

def box36647_12_gram63 : Tree 11 := .close 36 0x543131205397438595745374327472547492938243824372327043a8a49885a692a682a6a986a984986486547254749270424051502185a6a465a265426521658654725461547492
private theorem box36647_12_gram63_checked : box36647_12_gram63.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram61_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram63_run (by decide +kernel)

def box36647_12_gram61 : Tree 11 := .split 25 0x85a686547254749285a686547254749285a686547254749285a6865485a68654725474928564925485a67495426586949564 5 6 (63107408756382) box36647_12_gram62 box36647_12_gram63
private theorem box36647_12_gram61_checked : box36647_12_gram61.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram60_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram61_run box36647_12_gram61_left_eq box36647_12_gram61_right_eq box36647_12_gram62_checked box36647_12_gram63_checked

private def box36647_12_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram60_right.bind (run row36647Orientation.signs 8 0x827387427254749272547492725474929254915482a686a5426595648564))).map Grid.toRows)
private def box36647_12_gram64_run0 : Option (Grid 11) := box36647_12_gram64_run0Rows.map Grid.ofRows
private theorem box36647_12_gram64_run0_eq : (box36647_12_gram60_right.bind (run row36647Orientation.signs 8 0x827387427254749272547492725474929254915482a686a5426595648564)) = box36647_12_gram64_run0 := by decide +kernel

private def box36647_12_gram64_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram64_run0.bind (run row36647Orientation.signs 7 0x8273874272547492725474927254))).map Grid.toRows)
private def box36647_12_gram64_run8 : Option (Grid 11) := box36647_12_gram64_run8Rows.map Grid.ofRows
private theorem box36647_12_gram64_run8_eq : (box36647_12_gram64_run0.bind (run row36647Orientation.signs 7 0x8273874272547492725474927254)) = box36647_12_gram64_run8 := by decide +kernel

private theorem box36647_12_gram64_run : box36647_12_gram60_right.bind (run row36647Orientation.signs 15 0x827387427254749272547492725474929254915482a686a5426595648564) = box36647_12_gram64_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0x827387427254749272547492725474929254915482a686a5426595648564 box36647_12_gram64_run0_eq (box36647_12_gram64_run8_eq)

private def box36647_12_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram64_run8 0 0 5 6 (63107408756382) false).map Grid.toRows)
private def box36647_12_gram64_left : Option (Grid 11) := box36647_12_gram64_leftRows.map Grid.ofRows
private theorem box36647_12_gram64_left_eq : splitChild? row36647Orientation.signs box36647_12_gram64_run8 0 0 5 6 (63107408756382) false = box36647_12_gram64_left := by decide +kernel

private def box36647_12_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram64_run8 0 0 5 6 (63107408756382) true).map Grid.toRows)
private def box36647_12_gram64_right : Option (Grid 11) := box36647_12_gram64_rightRows.map Grid.ofRows
private theorem box36647_12_gram64_right_eq : splitChild? row36647Orientation.signs box36647_12_gram64_run8 0 0 5 6 (63107408756382) true = box36647_12_gram64_right := by decide +kernel

private def box36647_12_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram64_left.bind (run row36647Orientation.signs 8 0x7210725471547083749280928742904182a9a9649864865492547254915474924051502185a686a5a465a26542652165956485646154))).map Grid.toRows)
private def box36647_12_gram65_run0 : Option (Grid 11) := box36647_12_gram65_run0Rows.map Grid.ofRows
private theorem box36647_12_gram65_run0_eq : (box36647_12_gram64_left.bind (run row36647Orientation.signs 8 0x7210725471547083749280928742904182a9a9649864865492547254915474924051502185a686a5a465a26542652165956485646154)) = box36647_12_gram65_run0 := by decide +kernel

private def box36647_12_gram65_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram65_run0.bind (run row36647Orientation.signs 8 0x7210725471547083749280928742904182a9a9649864865492547254915474924051502185a6))).map Grid.toRows)
private def box36647_12_gram65_run8 : Option (Grid 11) := box36647_12_gram65_run8Rows.map Grid.ofRows
private theorem box36647_12_gram65_run8_eq : (box36647_12_gram65_run0.bind (run row36647Orientation.signs 8 0x7210725471547083749280928742904182a9a9649864865492547254915474924051502185a6)) = box36647_12_gram65_run8 := by decide +kernel

private def box36647_12_gram65_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram65_run8.bind (run row36647Orientation.signs 8 0x7210725471547083749280928742904182a9a9649864))).map Grid.toRows)
private def box36647_12_gram65_run16 : Option (Grid 11) := box36647_12_gram65_run16Rows.map Grid.ofRows
private theorem box36647_12_gram65_run16_eq : (box36647_12_gram65_run8.bind (run row36647Orientation.signs 8 0x7210725471547083749280928742904182a9a9649864)) = box36647_12_gram65_run16 := by decide +kernel

private def box36647_12_gram65_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram65_run16.bind (run row36647Orientation.signs 3 0x721072547154))).map Grid.toRows)
private def box36647_12_gram65_run24 : Option (Grid 11) := box36647_12_gram65_run24Rows.map Grid.ofRows
private theorem box36647_12_gram65_run24_eq : (box36647_12_gram65_run16.bind (run row36647Orientation.signs 3 0x721072547154)) = box36647_12_gram65_run24 := by decide +kernel

private theorem box36647_12_gram65_run : box36647_12_gram64_left.bind (run row36647Orientation.signs 27 0x7210725471547083749280928742904182a9a9649864865492547254915474924051502185a686a5a465a26542652165956485646154) = box36647_12_gram65_run24 :=
  run_from_eq row36647Orientation.signs 8 19 0x7210725471547083749280928742904182a9a9649864865492547254915474924051502185a686a5a465a26542652165956485646154 box36647_12_gram65_run0_eq (run_from_eq row36647Orientation.signs 8 11 0x7210725471547083749280928742904182a9a9649864865492547254915474924051502185a6 box36647_12_gram65_run8_eq (run_from_eq row36647Orientation.signs 8 3 0x7210725471547083749280928742904182a9a9649864 box36647_12_gram65_run16_eq (box36647_12_gram65_run24_eq)))

def box36647_12_gram65 : Tree 11 := .close 27 0x7210725471547083749280928742904182a9a9649864865492547254915474924051502185a686a5a465a26542652165956485646154
private theorem box36647_12_gram65_checked : box36647_12_gram65.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram64_left = true :=
  Tree.checkToFrom_close_eq box36647_12_gram65_run (by decide +kernel)

private def box36647_12_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram64_right.bind (run row36647Orientation.signs 8 0x7210715470838073749280928742904182a9a984a96498648654925472548273749287424051502185a682a686a5a465a2654265216572546154827374928742))).map Grid.toRows)
private def box36647_12_gram66_run0 : Option (Grid 11) := box36647_12_gram66_run0Rows.map Grid.ofRows
private theorem box36647_12_gram66_run0_eq : (box36647_12_gram64_right.bind (run row36647Orientation.signs 8 0x7210715470838073749280928742904182a9a984a96498648654925472548273749287424051502185a682a686a5a465a2654265216572546154827374928742)) = box36647_12_gram66_run0 := by decide +kernel

private def box36647_12_gram66_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram66_run0.bind (run row36647Orientation.signs 8 0x7210715470838073749280928742904182a9a984a96498648654925472548273749287424051502185a682a686a5a465))).map Grid.toRows)
private def box36647_12_gram66_run8 : Option (Grid 11) := box36647_12_gram66_run8Rows.map Grid.ofRows
private theorem box36647_12_gram66_run8_eq : (box36647_12_gram66_run0.bind (run row36647Orientation.signs 8 0x7210715470838073749280928742904182a9a984a96498648654925472548273749287424051502185a682a686a5a465)) = box36647_12_gram66_run8 := by decide +kernel

private def box36647_12_gram66_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram66_run8.bind (run row36647Orientation.signs 8 0x7210715470838073749280928742904182a9a984a96498648654925472548273))).map Grid.toRows)
private def box36647_12_gram66_run16 : Option (Grid 11) := box36647_12_gram66_run16Rows.map Grid.ofRows
private theorem box36647_12_gram66_run16_eq : (box36647_12_gram66_run8.bind (run row36647Orientation.signs 8 0x7210715470838073749280928742904182a9a984a96498648654925472548273)) = box36647_12_gram66_run16 := by decide +kernel

private def box36647_12_gram66_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram66_run16.bind (run row36647Orientation.signs 8 0x72107154708380737492809287429041))).map Grid.toRows)
private def box36647_12_gram66_run24 : Option (Grid 11) := box36647_12_gram66_run24Rows.map Grid.ofRows
private theorem box36647_12_gram66_run24_eq : (box36647_12_gram66_run16.bind (run row36647Orientation.signs 8 0x72107154708380737492809287429041)) = box36647_12_gram66_run24 := by decide +kernel

private theorem box36647_12_gram66_run : box36647_12_gram64_right.bind (run row36647Orientation.signs 32 0x7210715470838073749280928742904182a9a984a96498648654925472548273749287424051502185a682a686a5a465a2654265216572546154827374928742) = box36647_12_gram66_run24 :=
  run_from_eq row36647Orientation.signs 8 24 0x7210715470838073749280928742904182a9a984a96498648654925472548273749287424051502185a682a686a5a465a2654265216572546154827374928742 box36647_12_gram66_run0_eq (run_from_eq row36647Orientation.signs 8 16 0x7210715470838073749280928742904182a9a984a96498648654925472548273749287424051502185a682a686a5a465 box36647_12_gram66_run8_eq (run_from_eq row36647Orientation.signs 8 8 0x7210715470838073749280928742904182a9a984a96498648654925472548273 box36647_12_gram66_run16_eq (box36647_12_gram66_run24_eq)))

def box36647_12_gram66 : Tree 11 := .close 32 0x7210715470838073749280928742904182a9a984a96498648654925472548273749287424051502185a682a686a5a465a2654265216572546154827374928742
private theorem box36647_12_gram66_checked : box36647_12_gram66.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram64_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram66_run (by decide +kernel)

def box36647_12_gram64 : Tree 11 := .split 15 0x827387427254749272547492725474929254915482a686a5426595648564 5 6 (63107408756382) box36647_12_gram65 box36647_12_gram66
private theorem box36647_12_gram64_checked : box36647_12_gram64.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram60_right = true :=
  Tree.checkToFrom_split_eq box36647_12_gram64_run box36647_12_gram64_left_eq box36647_12_gram64_right_eq box36647_12_gram65_checked box36647_12_gram66_checked

def box36647_12_gram60 : Tree 11 := .split 1 0x4251 4 6 (-187378836967209) box36647_12_gram61 box36647_12_gram64
private theorem box36647_12_gram60_checked : box36647_12_gram60.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram59_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram60_run box36647_12_gram60_left_eq box36647_12_gram60_right_eq box36647_12_gram61_checked box36647_12_gram64_checked

private def box36647_12_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram59_right.bind (run row36647Orientation.signs 2 0x42654251))).map Grid.toRows)
private def box36647_12_gram67_run0 : Option (Grid 11) := box36647_12_gram67_run0Rows.map Grid.ofRows
private theorem box36647_12_gram67_run0_eq : (box36647_12_gram59_right.bind (run row36647Orientation.signs 2 0x42654251)) = box36647_12_gram67_run0 := by decide +kernel

private theorem box36647_12_gram67_run : box36647_12_gram59_right.bind (run row36647Orientation.signs 2 0x42654251) = box36647_12_gram67_run0 :=
  box36647_12_gram67_run0_eq

private def box36647_12_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram67_run0 0 0 4 6 (-187378836967209) false).map Grid.toRows)
private def box36647_12_gram67_left : Option (Grid 11) := box36647_12_gram67_leftRows.map Grid.ofRows
private theorem box36647_12_gram67_left_eq : splitChild? row36647Orientation.signs box36647_12_gram67_run0 0 0 4 6 (-187378836967209) false = box36647_12_gram67_left := by decide +kernel

private def box36647_12_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram67_run0 0 0 4 6 (-187378836967209) true).map Grid.toRows)
private def box36647_12_gram67_right : Option (Grid 11) := box36647_12_gram67_rightRows.map Grid.ofRows
private theorem box36647_12_gram67_right_eq : splitChild? row36647Orientation.signs box36647_12_gram67_run0 0 0 4 6 (-187378836967209) true = box36647_12_gram67_right := by decide +kernel

private def box36647_12_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram67_left.bind (run row36647Orientation.signs 8 0x85a6865485a686a4856492547495a46586949564))).map Grid.toRows)
private def box36647_12_gram68_run0 : Option (Grid 11) := box36647_12_gram68_run0Rows.map Grid.ofRows
private theorem box36647_12_gram68_run0_eq : (box36647_12_gram67_left.bind (run row36647Orientation.signs 8 0x85a6865485a686a4856492547495a46586949564)) = box36647_12_gram68_run0 := by decide +kernel

private def box36647_12_gram68_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram68_run0.bind (run row36647Orientation.signs 2 0x85a68654))).map Grid.toRows)
private def box36647_12_gram68_run8 : Option (Grid 11) := box36647_12_gram68_run8Rows.map Grid.ofRows
private theorem box36647_12_gram68_run8_eq : (box36647_12_gram68_run0.bind (run row36647Orientation.signs 2 0x85a68654)) = box36647_12_gram68_run8 := by decide +kernel

private theorem box36647_12_gram68_run : box36647_12_gram67_left.bind (run row36647Orientation.signs 10 0x85a6865485a686a4856492547495a46586949564) = box36647_12_gram68_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x85a6865485a686a4856492547495a46586949564 box36647_12_gram68_run0_eq (box36647_12_gram68_run8_eq)

private def box36647_12_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram68_run8 0 0 5 6 (63107408756382) false).map Grid.toRows)
private def box36647_12_gram68_left : Option (Grid 11) := box36647_12_gram68_leftRows.map Grid.ofRows
private theorem box36647_12_gram68_left_eq : splitChild? row36647Orientation.signs box36647_12_gram68_run8 0 0 5 6 (63107408756382) false = box36647_12_gram68_left := by decide +kernel

private def box36647_12_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram68_run8 0 0 5 6 (63107408756382) true).map Grid.toRows)
private def box36647_12_gram68_right : Option (Grid 11) := box36647_12_gram68_rightRows.map Grid.ofRows
private theorem box36647_12_gram68_right_eq : splitChild? row36647Orientation.signs box36647_12_gram68_run8 0 0 5 6 (63107408756382) true = box36647_12_gram68_right := by decide +kernel

private def box36647_12_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram68_left.bind (run row36647Orientation.signs 8 0x4351534131205397957432747254749293824382437243a882a6a384986486547254827374924372874285a682a686547254749285a6865492547254749243a885a6a465a2654265216595646154))).map Grid.toRows)
private def box36647_12_gram69_run0 : Option (Grid 11) := box36647_12_gram69_run0Rows.map Grid.ofRows
private theorem box36647_12_gram69_run0_eq : (box36647_12_gram68_left.bind (run row36647Orientation.signs 8 0x4351534131205397957432747254749293824382437243a882a6a384986486547254827374924372874285a682a686547254749285a6865492547254749243a885a6a465a2654265216595646154)) = box36647_12_gram69_run0 := by decide +kernel

private def box36647_12_gram69_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram69_run0.bind (run row36647Orientation.signs 8 0x4351534131205397957432747254749293824382437243a882a6a384986486547254827374924372874285a682a686547254749285a68654925472547492))).map Grid.toRows)
private def box36647_12_gram69_run8 : Option (Grid 11) := box36647_12_gram69_run8Rows.map Grid.ofRows
private theorem box36647_12_gram69_run8_eq : (box36647_12_gram69_run0.bind (run row36647Orientation.signs 8 0x4351534131205397957432747254749293824382437243a882a6a384986486547254827374924372874285a682a686547254749285a68654925472547492)) = box36647_12_gram69_run8 := by decide +kernel

private def box36647_12_gram69_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram69_run8.bind (run row36647Orientation.signs 8 0x4351534131205397957432747254749293824382437243a882a6a384986486547254827374924372874285a682a6))).map Grid.toRows)
private def box36647_12_gram69_run16 : Option (Grid 11) := box36647_12_gram69_run16Rows.map Grid.ofRows
private theorem box36647_12_gram69_run16_eq : (box36647_12_gram69_run8.bind (run row36647Orientation.signs 8 0x4351534131205397957432747254749293824382437243a882a6a384986486547254827374924372874285a682a6)) = box36647_12_gram69_run16 := by decide +kernel

private def box36647_12_gram69_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram69_run16.bind (run row36647Orientation.signs 8 0x4351534131205397957432747254749293824382437243a882a6a3849864))).map Grid.toRows)
private def box36647_12_gram69_run24 : Option (Grid 11) := box36647_12_gram69_run24Rows.map Grid.ofRows
private theorem box36647_12_gram69_run24_eq : (box36647_12_gram69_run16.bind (run row36647Orientation.signs 8 0x4351534131205397957432747254749293824382437243a882a6a3849864)) = box36647_12_gram69_run24 := by decide +kernel

private def box36647_12_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram69_run24.bind (run row36647Orientation.signs 7 0x4351534131205397957432747254))).map Grid.toRows)
private def box36647_12_gram69_run32 : Option (Grid 11) := box36647_12_gram69_run32Rows.map Grid.ofRows
private theorem box36647_12_gram69_run32_eq : (box36647_12_gram69_run24.bind (run row36647Orientation.signs 7 0x4351534131205397957432747254)) = box36647_12_gram69_run32 := by decide +kernel

private theorem box36647_12_gram69_run : box36647_12_gram68_left.bind (run row36647Orientation.signs 39 0x4351534131205397957432747254749293824382437243a882a6a384986486547254827374924372874285a682a686547254749285a6865492547254749243a885a6a465a2654265216595646154) = box36647_12_gram69_run32 :=
  run_from_eq row36647Orientation.signs 8 31 0x4351534131205397957432747254749293824382437243a882a6a384986486547254827374924372874285a682a686547254749285a6865492547254749243a885a6a465a2654265216595646154 box36647_12_gram69_run0_eq (run_from_eq row36647Orientation.signs 8 23 0x4351534131205397957432747254749293824382437243a882a6a384986486547254827374924372874285a682a686547254749285a68654925472547492 box36647_12_gram69_run8_eq (run_from_eq row36647Orientation.signs 8 15 0x4351534131205397957432747254749293824382437243a882a6a384986486547254827374924372874285a682a6 box36647_12_gram69_run16_eq (run_from_eq row36647Orientation.signs 8 7 0x4351534131205397957432747254749293824382437243a882a6a3849864 box36647_12_gram69_run24_eq (box36647_12_gram69_run32_eq))))

def box36647_12_gram69 : Tree 11 := .close 39 0x4351534131205397957432747254749293824382437243a882a6a384986486547254827374924372874285a682a686547254749285a6865492547254749243a885a6a465a2654265216595646154
private theorem box36647_12_gram69_checked : box36647_12_gram69.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram68_left = true :=
  Tree.checkToFrom_close_eq box36647_12_gram69_run (by decide +kernel)

private def box36647_12_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram68_right.bind (run row36647Orientation.signs 8 0x72107154708374928742804182a672548154749285a681658654725485a6865492544051502185a642a67495a465a265426521659564865461546152))).map Grid.toRows)
private def box36647_12_gram70_run0 : Option (Grid 11) := box36647_12_gram70_run0Rows.map Grid.ofRows
private theorem box36647_12_gram70_run0_eq : (box36647_12_gram68_right.bind (run row36647Orientation.signs 8 0x72107154708374928742804182a672548154749285a681658654725485a6865492544051502185a642a67495a465a265426521659564865461546152)) = box36647_12_gram70_run0 := by decide +kernel

private def box36647_12_gram70_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram70_run0.bind (run row36647Orientation.signs 8 0x72107154708374928742804182a672548154749285a681658654725485a6865492544051502185a642a67495))).map Grid.toRows)
private def box36647_12_gram70_run8 : Option (Grid 11) := box36647_12_gram70_run8Rows.map Grid.ofRows
private theorem box36647_12_gram70_run8_eq : (box36647_12_gram70_run0.bind (run row36647Orientation.signs 8 0x72107154708374928742804182a672548154749285a681658654725485a6865492544051502185a642a67495)) = box36647_12_gram70_run8 := by decide +kernel

private def box36647_12_gram70_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram70_run8.bind (run row36647Orientation.signs 8 0x72107154708374928742804182a672548154749285a6816586547254))).map Grid.toRows)
private def box36647_12_gram70_run16 : Option (Grid 11) := box36647_12_gram70_run16Rows.map Grid.ofRows
private theorem box36647_12_gram70_run16_eq : (box36647_12_gram70_run8.bind (run row36647Orientation.signs 8 0x72107154708374928742804182a672548154749285a6816586547254)) = box36647_12_gram70_run16 := by decide +kernel

private def box36647_12_gram70_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram70_run16.bind (run row36647Orientation.signs 6 0x721071547083749287428041))).map Grid.toRows)
private def box36647_12_gram70_run24 : Option (Grid 11) := box36647_12_gram70_run24Rows.map Grid.ofRows
private theorem box36647_12_gram70_run24_eq : (box36647_12_gram70_run16.bind (run row36647Orientation.signs 6 0x721071547083749287428041)) = box36647_12_gram70_run24 := by decide +kernel

private theorem box36647_12_gram70_run : box36647_12_gram68_right.bind (run row36647Orientation.signs 30 0x72107154708374928742804182a672548154749285a681658654725485a6865492544051502185a642a67495a465a265426521659564865461546152) = box36647_12_gram70_run24 :=
  run_from_eq row36647Orientation.signs 8 22 0x72107154708374928742804182a672548154749285a681658654725485a6865492544051502185a642a67495a465a265426521659564865461546152 box36647_12_gram70_run0_eq (run_from_eq row36647Orientation.signs 8 14 0x72107154708374928742804182a672548154749285a681658654725485a6865492544051502185a642a67495 box36647_12_gram70_run8_eq (run_from_eq row36647Orientation.signs 8 6 0x72107154708374928742804182a672548154749285a6816586547254 box36647_12_gram70_run16_eq (box36647_12_gram70_run24_eq)))

def box36647_12_gram70 : Tree 11 := .close 30 0x72107154708374928742804182a672548154749285a681658654725485a6865492544051502185a642a67495a465a265426521659564865461546152
private theorem box36647_12_gram70_checked : box36647_12_gram70.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram68_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram70_run (by decide +kernel)

def box36647_12_gram68 : Tree 11 := .split 10 0x85a6865485a686a4856492547495a46586949564 5 6 (63107408756382) box36647_12_gram69 box36647_12_gram70
private theorem box36647_12_gram68_checked : box36647_12_gram68.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram67_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram68_run box36647_12_gram68_left_eq box36647_12_gram68_right_eq box36647_12_gram69_checked box36647_12_gram70_checked

private def box36647_12_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram67_right.bind (run row36647Orientation.signs 8 0x725482737492874272548273749287427254749282a998647254749285a682a686a4a9649254a465426595648564))).map Grid.toRows)
private def box36647_12_gram71_run0 : Option (Grid 11) := box36647_12_gram71_run0Rows.map Grid.ofRows
private theorem box36647_12_gram71_run0_eq : (box36647_12_gram67_right.bind (run row36647Orientation.signs 8 0x725482737492874272548273749287427254749282a998647254749285a682a686a4a9649254a465426595648564)) = box36647_12_gram71_run0 := by decide +kernel

private def box36647_12_gram71_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram71_run0.bind (run row36647Orientation.signs 8 0x725482737492874272548273749287427254749282a998647254749285a6))).map Grid.toRows)
private def box36647_12_gram71_run8 : Option (Grid 11) := box36647_12_gram71_run8Rows.map Grid.ofRows
private theorem box36647_12_gram71_run8_eq : (box36647_12_gram71_run0.bind (run row36647Orientation.signs 8 0x725482737492874272548273749287427254749282a998647254749285a6)) = box36647_12_gram71_run8 := by decide +kernel

private def box36647_12_gram71_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram71_run8.bind (run row36647Orientation.signs 7 0x7254827374928742725482737492))).map Grid.toRows)
private def box36647_12_gram71_run16 : Option (Grid 11) := box36647_12_gram71_run16Rows.map Grid.ofRows
private theorem box36647_12_gram71_run16_eq : (box36647_12_gram71_run8.bind (run row36647Orientation.signs 7 0x7254827374928742725482737492)) = box36647_12_gram71_run16 := by decide +kernel

private theorem box36647_12_gram71_run : box36647_12_gram67_right.bind (run row36647Orientation.signs 23 0x725482737492874272548273749287427254749282a998647254749285a682a686a4a9649254a465426595648564) = box36647_12_gram71_run16 :=
  run_from_eq row36647Orientation.signs 8 15 0x725482737492874272548273749287427254749282a998647254749285a682a686a4a9649254a465426595648564 box36647_12_gram71_run0_eq (run_from_eq row36647Orientation.signs 8 7 0x725482737492874272548273749287427254749282a998647254749285a6 box36647_12_gram71_run8_eq (box36647_12_gram71_run16_eq))

private def box36647_12_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram71_run16 0 0 5 6 (63107408756382) false).map Grid.toRows)
private def box36647_12_gram71_left : Option (Grid 11) := box36647_12_gram71_leftRows.map Grid.ofRows
private theorem box36647_12_gram71_left_eq : splitChild? row36647Orientation.signs box36647_12_gram71_run16 0 0 5 6 (63107408756382) false = box36647_12_gram71_left := by decide +kernel

private def box36647_12_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram71_run16 0 0 5 6 (63107408756382) true).map Grid.toRows)
private def box36647_12_gram71_right : Option (Grid 11) := box36647_12_gram71_rightRows.map Grid.ofRows
private theorem box36647_12_gram71_right_eq : splitChild? row36647Orientation.signs box36647_12_gram71_run16 0 0 5 6 (63107408756382) true = box36647_12_gram71_right := by decide +kernel

private def box36647_12_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram71_left.bind (run row36647Orientation.signs 8 0x1075507471547083408380737492438280724072874270213270712082a980a943a8a3849864725471547083827374928092437298428742904182a986a4a964986492547254915482737492a062605287424051502186a5a465a26542652165956485646154))).map Grid.toRows)
private def box36647_12_gram72_run0 : Option (Grid 11) := box36647_12_gram72_run0Rows.map Grid.ofRows
private theorem box36647_12_gram72_run0_eq : (box36647_12_gram71_left.bind (run row36647Orientation.signs 8 0x1075507471547083408380737492438280724072874270213270712082a980a943a8a3849864725471547083827374928092437298428742904182a986a4a964986492547254915482737492a062605287424051502186a5a465a26542652165956485646154)) = box36647_12_gram72_run0 := by decide +kernel

private def box36647_12_gram72_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram72_run0.bind (run row36647Orientation.signs 8 0x1075507471547083408380737492438280724072874270213270712082a980a943a8a3849864725471547083827374928092437298428742904182a986a4a964986492547254915482737492a0626052874240515021))).map Grid.toRows)
private def box36647_12_gram72_run8 : Option (Grid 11) := box36647_12_gram72_run8Rows.map Grid.ofRows
private theorem box36647_12_gram72_run8_eq : (box36647_12_gram72_run0.bind (run row36647Orientation.signs 8 0x1075507471547083408380737492438280724072874270213270712082a980a943a8a3849864725471547083827374928092437298428742904182a986a4a964986492547254915482737492a0626052874240515021)) = box36647_12_gram72_run8 := by decide +kernel

private def box36647_12_gram72_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram72_run8.bind (run row36647Orientation.signs 8 0x1075507471547083408380737492438280724072874270213270712082a980a943a8a3849864725471547083827374928092437298428742904182a986a4a964986492547254))).map Grid.toRows)
private def box36647_12_gram72_run16 : Option (Grid 11) := box36647_12_gram72_run16Rows.map Grid.ofRows
private theorem box36647_12_gram72_run16_eq : (box36647_12_gram72_run8.bind (run row36647Orientation.signs 8 0x1075507471547083408380737492438280724072874270213270712082a980a943a8a3849864725471547083827374928092437298428742904182a986a4a964986492547254)) = box36647_12_gram72_run16 := by decide +kernel

private def box36647_12_gram72_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram72_run16.bind (run row36647Orientation.signs 8 0x1075507471547083408380737492438280724072874270213270712082a980a943a8a384986472547154708382737492809243729842))).map Grid.toRows)
private def box36647_12_gram72_run24 : Option (Grid 11) := box36647_12_gram72_run24Rows.map Grid.ofRows
private theorem box36647_12_gram72_run24_eq : (box36647_12_gram72_run16.bind (run row36647Orientation.signs 8 0x1075507471547083408380737492438280724072874270213270712082a980a943a8a384986472547154708382737492809243729842)) = box36647_12_gram72_run24 := by decide +kernel

private def box36647_12_gram72_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram72_run24.bind (run row36647Orientation.signs 8 0x1075507471547083408380737492438280724072874270213270712082a980a943a8a3849864))).map Grid.toRows)
private def box36647_12_gram72_run32 : Option (Grid 11) := box36647_12_gram72_run32Rows.map Grid.ofRows
private theorem box36647_12_gram72_run32_eq : (box36647_12_gram72_run24.bind (run row36647Orientation.signs 8 0x1075507471547083408380737492438280724072874270213270712082a980a943a8a3849864)) = box36647_12_gram72_run32 := by decide +kernel

private def box36647_12_gram72_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram72_run32.bind (run row36647Orientation.signs 8 0x10755074715470834083807374924382807240728742))).map Grid.toRows)
private def box36647_12_gram72_run40 : Option (Grid 11) := box36647_12_gram72_run40Rows.map Grid.ofRows
private theorem box36647_12_gram72_run40_eq : (box36647_12_gram72_run32.bind (run row36647Orientation.signs 8 0x10755074715470834083807374924382807240728742)) = box36647_12_gram72_run40 := by decide +kernel

private def box36647_12_gram72_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram72_run40.bind (run row36647Orientation.signs 3 0x107550747154))).map Grid.toRows)
private def box36647_12_gram72_run48 : Option (Grid 11) := box36647_12_gram72_run48Rows.map Grid.ofRows
private theorem box36647_12_gram72_run48_eq : (box36647_12_gram72_run40.bind (run row36647Orientation.signs 3 0x107550747154)) = box36647_12_gram72_run48 := by decide +kernel

private theorem box36647_12_gram72_run : box36647_12_gram71_left.bind (run row36647Orientation.signs 51 0x1075507471547083408380737492438280724072874270213270712082a980a943a8a3849864725471547083827374928092437298428742904182a986a4a964986492547254915482737492a062605287424051502186a5a465a26542652165956485646154) = box36647_12_gram72_run48 :=
  run_from_eq row36647Orientation.signs 8 43 0x1075507471547083408380737492438280724072874270213270712082a980a943a8a3849864725471547083827374928092437298428742904182a986a4a964986492547254915482737492a062605287424051502186a5a465a26542652165956485646154 box36647_12_gram72_run0_eq (run_from_eq row36647Orientation.signs 8 35 0x1075507471547083408380737492438280724072874270213270712082a980a943a8a3849864725471547083827374928092437298428742904182a986a4a964986492547254915482737492a0626052874240515021 box36647_12_gram72_run8_eq (run_from_eq row36647Orientation.signs 8 27 0x1075507471547083408380737492438280724072874270213270712082a980a943a8a3849864725471547083827374928092437298428742904182a986a4a964986492547254 box36647_12_gram72_run16_eq (run_from_eq row36647Orientation.signs 8 19 0x1075507471547083408380737492438280724072874270213270712082a980a943a8a384986472547154708382737492809243729842 box36647_12_gram72_run24_eq (run_from_eq row36647Orientation.signs 8 11 0x1075507471547083408380737492438280724072874270213270712082a980a943a8a3849864 box36647_12_gram72_run32_eq (run_from_eq row36647Orientation.signs 8 3 0x10755074715470834083807374924382807240728742 box36647_12_gram72_run40_eq (box36647_12_gram72_run48_eq))))))

def box36647_12_gram72 : Tree 11 := .close 51 0x1075507471547083408380737492438280724072874270213270712082a980a943a8a3849864725471547083827374928092437298428742904182a986a4a964986492547254915482737492a062605287424051502186a5a465a26542652165956485646154
private theorem box36647_12_gram72_checked : box36647_12_gram72.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram71_left = true :=
  Tree.checkToFrom_close_eq box36647_12_gram72_run (by decide +kernel)

private def box36647_12_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram71_right.bind (run row36647Orientation.signs 8 0x217071207210725471547083807374928092984287429041702182a9a9649864865492547254915471548273405287424051502182a985a686a5a465a26542652165956472546154827374928742))).map Grid.toRows)
private def box36647_12_gram73_run0 : Option (Grid 11) := box36647_12_gram73_run0Rows.map Grid.ofRows
private theorem box36647_12_gram73_run0_eq : (box36647_12_gram71_right.bind (run row36647Orientation.signs 8 0x217071207210725471547083807374928092984287429041702182a9a9649864865492547254915471548273405287424051502182a985a686a5a465a26542652165956472546154827374928742)) = box36647_12_gram73_run0 := by decide +kernel

private def box36647_12_gram73_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram73_run0.bind (run row36647Orientation.signs 8 0x217071207210725471547083807374928092984287429041702182a9a9649864865492547254915471548273405287424051502182a985a686a5a465a265))).map Grid.toRows)
private def box36647_12_gram73_run8 : Option (Grid 11) := box36647_12_gram73_run8Rows.map Grid.ofRows
private theorem box36647_12_gram73_run8_eq : (box36647_12_gram73_run0.bind (run row36647Orientation.signs 8 0x217071207210725471547083807374928092984287429041702182a9a9649864865492547254915471548273405287424051502182a985a686a5a465a265)) = box36647_12_gram73_run8 := by decide +kernel

private def box36647_12_gram73_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram73_run8.bind (run row36647Orientation.signs 8 0x217071207210725471547083807374928092984287429041702182a9a96498648654925472549154715482734052))).map Grid.toRows)
private def box36647_12_gram73_run16 : Option (Grid 11) := box36647_12_gram73_run16Rows.map Grid.ofRows
private theorem box36647_12_gram73_run16_eq : (box36647_12_gram73_run8.bind (run row36647Orientation.signs 8 0x217071207210725471547083807374928092984287429041702182a9a96498648654925472549154715482734052)) = box36647_12_gram73_run16 := by decide +kernel

private def box36647_12_gram73_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram73_run16.bind (run row36647Orientation.signs 8 0x217071207210725471547083807374928092984287429041702182a9a964))).map Grid.toRows)
private def box36647_12_gram73_run24 : Option (Grid 11) := box36647_12_gram73_run24Rows.map Grid.ofRows
private theorem box36647_12_gram73_run24_eq : (box36647_12_gram73_run16.bind (run row36647Orientation.signs 8 0x217071207210725471547083807374928092984287429041702182a9a964)) = box36647_12_gram73_run24 := by decide +kernel

private def box36647_12_gram73_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram73_run24.bind (run row36647Orientation.signs 7 0x2170712072107254715470838073))).map Grid.toRows)
private def box36647_12_gram73_run32 : Option (Grid 11) := box36647_12_gram73_run32Rows.map Grid.ofRows
private theorem box36647_12_gram73_run32_eq : (box36647_12_gram73_run24.bind (run row36647Orientation.signs 7 0x2170712072107254715470838073)) = box36647_12_gram73_run32 := by decide +kernel

private theorem box36647_12_gram73_run : box36647_12_gram71_right.bind (run row36647Orientation.signs 39 0x217071207210725471547083807374928092984287429041702182a9a9649864865492547254915471548273405287424051502182a985a686a5a465a26542652165956472546154827374928742) = box36647_12_gram73_run32 :=
  run_from_eq row36647Orientation.signs 8 31 0x217071207210725471547083807374928092984287429041702182a9a9649864865492547254915471548273405287424051502182a985a686a5a465a26542652165956472546154827374928742 box36647_12_gram73_run0_eq (run_from_eq row36647Orientation.signs 8 23 0x217071207210725471547083807374928092984287429041702182a9a9649864865492547254915471548273405287424051502182a985a686a5a465a265 box36647_12_gram73_run8_eq (run_from_eq row36647Orientation.signs 8 15 0x217071207210725471547083807374928092984287429041702182a9a96498648654925472549154715482734052 box36647_12_gram73_run16_eq (run_from_eq row36647Orientation.signs 8 7 0x217071207210725471547083807374928092984287429041702182a9a964 box36647_12_gram73_run24_eq (box36647_12_gram73_run32_eq))))

def box36647_12_gram73 : Tree 11 := .close 39 0x217071207210725471547083807374928092984287429041702182a9a9649864865492547254915471548273405287424051502182a985a686a5a465a26542652165956472546154827374928742
private theorem box36647_12_gram73_checked : box36647_12_gram73.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram71_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram73_run (by decide +kernel)

def box36647_12_gram71 : Tree 11 := .split 23 0x725482737492874272548273749287427254749282a998647254749285a682a686a4a9649254a465426595648564 5 6 (63107408756382) box36647_12_gram72 box36647_12_gram73
private theorem box36647_12_gram71_checked : box36647_12_gram71.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram67_right = true :=
  Tree.checkToFrom_split_eq box36647_12_gram71_run box36647_12_gram71_left_eq box36647_12_gram71_right_eq box36647_12_gram72_checked box36647_12_gram73_checked

def box36647_12_gram67 : Tree 11 := .split 2 0x42654251 4 6 (-187378836967209) box36647_12_gram68 box36647_12_gram71
private theorem box36647_12_gram67_checked : box36647_12_gram67.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram59_right = true :=
  Tree.checkToFrom_split_eq box36647_12_gram67_run box36647_12_gram67_left_eq box36647_12_gram67_right_eq box36647_12_gram68_checked box36647_12_gram71_checked

def box36647_12_gram59 : Tree 11 := .split 3 0xa26521656152 4 5 (38253123114217) box36647_12_gram60 box36647_12_gram67
theorem box36647_12_gram59_checked : box36647_12_gram59.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram58_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram59_run box36647_12_gram59_left_eq box36647_12_gram59_right_eq box36647_12_gram60_checked box36647_12_gram67_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
