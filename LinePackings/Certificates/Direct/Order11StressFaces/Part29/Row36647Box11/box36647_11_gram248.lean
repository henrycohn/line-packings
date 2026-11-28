module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box11.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box11.Bounds

/-! # Gram checks for row 36647 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_11_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram228_right.bind (run row36647Orientation.signs 5 0x21a66194915442a69564))).map Grid.toRows)
private def box36647_11_gram248_run0 : Option (Grid 11) := box36647_11_gram248_run0Rows.map Grid.ofRows
private theorem box36647_11_gram248_run0_eq : (box36647_11_gram228_right.bind (run row36647Orientation.signs 5 0x21a66194915442a69564)) = box36647_11_gram248_run0 := by decide +kernel

private theorem box36647_11_gram248_run : box36647_11_gram228_right.bind (run row36647Orientation.signs 5 0x21a66194915442a69564) = box36647_11_gram248_run0 :=
  box36647_11_gram248_run0_eq

private def box36647_11_gram248_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram248_run0 0 0 5 6 (124518222493661) false).map Grid.toRows)
private def box36647_11_gram248_left : Option (Grid 11) := box36647_11_gram248_leftRows.map Grid.ofRows
private theorem box36647_11_gram248_left_eq : splitChild? row36647Orientation.signs box36647_11_gram248_run0 0 0 5 6 (124518222493661) false = box36647_11_gram248_left := by decide +kernel

private def box36647_11_gram248_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram248_run0 0 0 5 6 (124518222493661) true).map Grid.toRows)
private def box36647_11_gram248_right : Option (Grid 11) := box36647_11_gram248_rightRows.map Grid.ofRows
private theorem box36647_11_gram248_right_eq : splitChild? row36647Orientation.signs box36647_11_gram248_run0 0 0 5 6 (124518222493661) true = box36647_11_gram248_right := by decide +kernel

private def box36647_11_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram248_left.bind (run row36647Orientation.signs 8 0xa05250615021615243a8a465a26521656152))).map Grid.toRows)
private def box36647_11_gram249_run0 : Option (Grid 11) := box36647_11_gram249_run0Rows.map Grid.ofRows
private theorem box36647_11_gram249_run0_eq : (box36647_11_gram248_left.bind (run row36647Orientation.signs 8 0xa05250615021615243a8a465a26521656152)) = box36647_11_gram249_run0 := by decide +kernel

private def box36647_11_gram249_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram249_run0.bind (run row36647Orientation.signs 1 0xa052))).map Grid.toRows)
private def box36647_11_gram249_run8 : Option (Grid 11) := box36647_11_gram249_run8Rows.map Grid.ofRows
private theorem box36647_11_gram249_run8_eq : (box36647_11_gram249_run0.bind (run row36647Orientation.signs 1 0xa052)) = box36647_11_gram249_run8 := by decide +kernel

private theorem box36647_11_gram249_run : box36647_11_gram248_left.bind (run row36647Orientation.signs 9 0xa05250615021615243a8a465a26521656152) = box36647_11_gram249_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0xa05250615021615243a8a465a26521656152 box36647_11_gram249_run0_eq (box36647_11_gram249_run8_eq)

private def box36647_11_gram249_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram249_run8 0 0 4 5 (12231384150709) false).map Grid.toRows)
private def box36647_11_gram249_left : Option (Grid 11) := box36647_11_gram249_leftRows.map Grid.ofRows
private theorem box36647_11_gram249_left_eq : splitChild? row36647Orientation.signs box36647_11_gram249_run8 0 0 4 5 (12231384150709) false = box36647_11_gram249_left := by decide +kernel

private def box36647_11_gram249_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram249_run8 0 0 4 5 (12231384150709) true).map Grid.toRows)
private def box36647_11_gram249_right : Option (Grid 11) := box36647_11_gram249_rightRows.map Grid.ofRows
private theorem box36647_11_gram249_right_eq : splitChild? row36647Orientation.signs box36647_11_gram249_run8 0 0 4 5 (12231384150709) true = box36647_11_gram249_right := by decide +kernel

private def box36647_11_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram249_left.bind (run row36647Orientation.signs 3 0x82a660525041))).map Grid.toRows)
private def box36647_11_gram250_run0 : Option (Grid 11) := box36647_11_gram250_run0Rows.map Grid.ofRows
private theorem box36647_11_gram250_run0_eq : (box36647_11_gram249_left.bind (run row36647Orientation.signs 3 0x82a660525041)) = box36647_11_gram250_run0 := by decide +kernel

private theorem box36647_11_gram250_run : box36647_11_gram249_left.bind (run row36647Orientation.signs 3 0x82a660525041) = box36647_11_gram250_run0 :=
  box36647_11_gram250_run0_eq

private def box36647_11_gram250_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram250_run0 0 0 4 6 (-161947168607979) false).map Grid.toRows)
private def box36647_11_gram250_left : Option (Grid 11) := box36647_11_gram250_leftRows.map Grid.ofRows
private theorem box36647_11_gram250_left_eq : splitChild? row36647Orientation.signs box36647_11_gram250_run0 0 0 4 6 (-161947168607979) false = box36647_11_gram250_left := by decide +kernel

private def box36647_11_gram250_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram250_run0 0 0 4 6 (-161947168607979) true).map Grid.toRows)
private def box36647_11_gram250_right : Option (Grid 11) := box36647_11_gram250_rightRows.map Grid.ofRows
private theorem box36647_11_gram250_right_eq : splitChild? row36647Orientation.signs box36647_11_gram250_run0 0 0 4 6 (-161947168607979) true = box36647_11_gram250_right := by decide +kernel

private def box36647_11_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram250_left.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a681949864856486549154506185a686a48694619495649164))).map Grid.toRows)
private def box36647_11_gram251_run0 : Option (Grid 11) := box36647_11_gram251_run0Rows.map Grid.ofRows
private theorem box36647_11_gram251_run0_eq : (box36647_11_gram250_left.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a681949864856486549154506185a686a48694619495649164)) = box36647_11_gram251_run0 := by decide +kernel

private def box36647_11_gram251_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram251_run0.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a68194986485648654))).map Grid.toRows)
private def box36647_11_gram251_run8 : Option (Grid 11) := box36647_11_gram251_run8Rows.map Grid.ofRows
private theorem box36647_11_gram251_run8_eq : (box36647_11_gram251_run0.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a68194986485648654)) = box36647_11_gram251_run8 := by decide +kernel

private def box36647_11_gram251_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram251_run8.bind (run row36647Orientation.signs 3 0x85a6865485a6))).map Grid.toRows)
private def box36647_11_gram251_run16 : Option (Grid 11) := box36647_11_gram251_run16Rows.map Grid.ofRows
private theorem box36647_11_gram251_run16_eq : (box36647_11_gram251_run8.bind (run row36647Orientation.signs 3 0x85a6865485a6)) = box36647_11_gram251_run16 := by decide +kernel

private theorem box36647_11_gram251_run : box36647_11_gram250_left.bind (run row36647Orientation.signs 19 0x85a6865485a6865485a6865485a681949864856486549154506185a686a48694619495649164) = box36647_11_gram251_run16 :=
  run_from_eq row36647Orientation.signs 8 11 0x85a6865485a6865485a6865485a681949864856486549154506185a686a48694619495649164 box36647_11_gram251_run0_eq (run_from_eq row36647Orientation.signs 8 3 0x85a6865485a6865485a6865485a68194986485648654 box36647_11_gram251_run8_eq (box36647_11_gram251_run16_eq))

private def box36647_11_gram251_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram251_run16 0 0 5 6 (112041907122222) false).map Grid.toRows)
private def box36647_11_gram251_left : Option (Grid 11) := box36647_11_gram251_leftRows.map Grid.ofRows
private theorem box36647_11_gram251_left_eq : splitChild? row36647Orientation.signs box36647_11_gram251_run16 0 0 5 6 (112041907122222) false = box36647_11_gram251_left := by decide +kernel

private def box36647_11_gram251_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram251_run16 0 0 5 6 (112041907122222) true).map Grid.toRows)
private def box36647_11_gram251_right : Option (Grid 11) := box36647_11_gram251_rightRows.map Grid.ofRows
private theorem box36647_11_gram251_right_eq : splitChild? row36647Orientation.signs box36647_11_gram251_run16 0 0 5 6 (112041907122222) true = box36647_11_gram251_right := by decide +kernel

private def box36647_11_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram251_left.bind (run row36647Orientation.signs 8 0x8230321082a992a6a9843274a96498648654725431544382821085a682a681a67495a465a2654265a1652165806595648564865461525061))).map Grid.toRows)
private def box36647_11_gram252_run0 : Option (Grid 11) := box36647_11_gram252_run0Rows.map Grid.ofRows
private theorem box36647_11_gram252_run0_eq : (box36647_11_gram251_left.bind (run row36647Orientation.signs 8 0x8230321082a992a6a9843274a96498648654725431544382821085a682a681a67495a465a2654265a1652165806595648564865461525061)) = box36647_11_gram252_run0 := by decide +kernel

private def box36647_11_gram252_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram252_run0.bind (run row36647Orientation.signs 8 0x8230321082a992a6a9843274a96498648654725431544382821085a682a681a67495a465a2654265))).map Grid.toRows)
private def box36647_11_gram252_run8 : Option (Grid 11) := box36647_11_gram252_run8Rows.map Grid.ofRows
private theorem box36647_11_gram252_run8_eq : (box36647_11_gram252_run0.bind (run row36647Orientation.signs 8 0x8230321082a992a6a9843274a96498648654725431544382821085a682a681a67495a465a2654265)) = box36647_11_gram252_run8 := by decide +kernel

private def box36647_11_gram252_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram252_run8.bind (run row36647Orientation.signs 8 0x8230321082a992a6a9843274a96498648654725431544382))).map Grid.toRows)
private def box36647_11_gram252_run16 : Option (Grid 11) := box36647_11_gram252_run16Rows.map Grid.ofRows
private theorem box36647_11_gram252_run16_eq : (box36647_11_gram252_run8.bind (run row36647Orientation.signs 8 0x8230321082a992a6a9843274a96498648654725431544382)) = box36647_11_gram252_run16 := by decide +kernel

private def box36647_11_gram252_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram252_run16.bind (run row36647Orientation.signs 4 0x8230321082a992a6))).map Grid.toRows)
private def box36647_11_gram252_run24 : Option (Grid 11) := box36647_11_gram252_run24Rows.map Grid.ofRows
private theorem box36647_11_gram252_run24_eq : (box36647_11_gram252_run16.bind (run row36647Orientation.signs 4 0x8230321082a992a6)) = box36647_11_gram252_run24 := by decide +kernel

private theorem box36647_11_gram252_run : box36647_11_gram251_left.bind (run row36647Orientation.signs 28 0x8230321082a992a6a9843274a96498648654725431544382821085a682a681a67495a465a2654265a1652165806595648564865461525061) = box36647_11_gram252_run24 :=
  run_from_eq row36647Orientation.signs 8 20 0x8230321082a992a6a9843274a96498648654725431544382821085a682a681a67495a465a2654265a1652165806595648564865461525061 box36647_11_gram252_run0_eq (run_from_eq row36647Orientation.signs 8 12 0x8230321082a992a6a9843274a96498648654725431544382821085a682a681a67495a465a2654265 box36647_11_gram252_run8_eq (run_from_eq row36647Orientation.signs 8 4 0x8230321082a992a6a9843274a96498648654725431544382 box36647_11_gram252_run16_eq (box36647_11_gram252_run24_eq)))

def box36647_11_gram252 : Tree 11 := .close 28 0x8230321082a992a6a9843274a96498648654725431544382821085a682a681a67495a465a2654265a1652165806595648564865461525061
private theorem box36647_11_gram252_checked : box36647_11_gram252.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram251_left = true :=
  Tree.checkToFrom_close_eq box36647_11_gram252_run (by decide +kernel)

private def box36647_11_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram251_right.bind (run row36647Orientation.signs 8 0x86528230321085a632748654725431544382821085a682a681a67495a2654265a165216580659564865461526052))).map Grid.toRows)
private def box36647_11_gram253_run0 : Option (Grid 11) := box36647_11_gram253_run0Rows.map Grid.ofRows
private theorem box36647_11_gram253_run0_eq : (box36647_11_gram251_right.bind (run row36647Orientation.signs 8 0x86528230321085a632748654725431544382821085a682a681a67495a2654265a165216580659564865461526052)) = box36647_11_gram253_run0 := by decide +kernel

private def box36647_11_gram253_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram253_run0.bind (run row36647Orientation.signs 8 0x86528230321085a632748654725431544382821085a682a681a67495a265))).map Grid.toRows)
private def box36647_11_gram253_run8 : Option (Grid 11) := box36647_11_gram253_run8Rows.map Grid.ofRows
private theorem box36647_11_gram253_run8_eq : (box36647_11_gram253_run0.bind (run row36647Orientation.signs 8 0x86528230321085a632748654725431544382821085a682a681a67495a265)) = box36647_11_gram253_run8 := by decide +kernel

private def box36647_11_gram253_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram253_run8.bind (run row36647Orientation.signs 7 0x86528230321085a6327486547254))).map Grid.toRows)
private def box36647_11_gram253_run16 : Option (Grid 11) := box36647_11_gram253_run16Rows.map Grid.ofRows
private theorem box36647_11_gram253_run16_eq : (box36647_11_gram253_run8.bind (run row36647Orientation.signs 7 0x86528230321085a6327486547254)) = box36647_11_gram253_run16 := by decide +kernel

private theorem box36647_11_gram253_run : box36647_11_gram251_right.bind (run row36647Orientation.signs 23 0x86528230321085a632748654725431544382821085a682a681a67495a2654265a165216580659564865461526052) = box36647_11_gram253_run16 :=
  run_from_eq row36647Orientation.signs 8 15 0x86528230321085a632748654725431544382821085a682a681a67495a2654265a165216580659564865461526052 box36647_11_gram253_run0_eq (run_from_eq row36647Orientation.signs 8 7 0x86528230321085a632748654725431544382821085a682a681a67495a265 box36647_11_gram253_run8_eq (box36647_11_gram253_run16_eq))

def box36647_11_gram253 : Tree 11 := .close 23 0x86528230321085a632748654725431544382821085a682a681a67495a2654265a165216580659564865461526052
private theorem box36647_11_gram253_checked : box36647_11_gram253.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram251_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram253_run (by decide +kernel)

def box36647_11_gram251 : Tree 11 := .split 19 0x85a6865485a6865485a6865485a681949864856486549154506185a686a48694619495649164 5 6 (112041907122222) box36647_11_gram252 box36647_11_gram253
private theorem box36647_11_gram251_checked : box36647_11_gram251.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram250_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram251_run box36647_11_gram251_left_eq box36647_11_gram251_right_eq box36647_11_gram252_checked box36647_11_gram253_checked

private def box36647_11_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram250_right.bind (run row36647Orientation.signs 8 0x986481648061406186a48194a96492544052a465426540656194986495649164))).map Grid.toRows)
private def box36647_11_gram254_run0 : Option (Grid 11) := box36647_11_gram254_run0Rows.map Grid.ofRows
private theorem box36647_11_gram254_run0_eq : (box36647_11_gram250_right.bind (run row36647Orientation.signs 8 0x986481648061406186a48194a96492544052a465426540656194986495649164)) = box36647_11_gram254_run0 := by decide +kernel

private def box36647_11_gram254_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram254_run0.bind (run row36647Orientation.signs 8 0x986481648061406186a48194a9649254))).map Grid.toRows)
private def box36647_11_gram254_run8 : Option (Grid 11) := box36647_11_gram254_run8Rows.map Grid.ofRows
private theorem box36647_11_gram254_run8_eq : (box36647_11_gram254_run0.bind (run row36647Orientation.signs 8 0x986481648061406186a48194a9649254)) = box36647_11_gram254_run8 := by decide +kernel

private theorem box36647_11_gram254_run : box36647_11_gram250_right.bind (run row36647Orientation.signs 16 0x986481648061406186a48194a96492544052a465426540656194986495649164) = box36647_11_gram254_run8 :=
  run_from_eq row36647Orientation.signs 8 8 0x986481648061406186a48194a96492544052a465426540656194986495649164 box36647_11_gram254_run0_eq (box36647_11_gram254_run8_eq)

private def box36647_11_gram254_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram254_run8 0 0 5 6 (112041907122222) false).map Grid.toRows)
private def box36647_11_gram254_left : Option (Grid 11) := box36647_11_gram254_leftRows.map Grid.ofRows
private theorem box36647_11_gram254_left_eq : splitChild? row36647Orientation.signs box36647_11_gram254_run8 0 0 5 6 (112041907122222) false = box36647_11_gram254_left := by decide +kernel

private def box36647_11_gram254_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram254_run8 0 0 5 6 (112041907122222) true).map Grid.toRows)
private def box36647_11_gram254_right : Option (Grid 11) := box36647_11_gram254_rightRows.map Grid.ofRows
private theorem box36647_11_gram254_right_eq : splitChild? row36647Orientation.signs box36647_11_gram254_run8 0 0 5 6 (112041907122222) true = box36647_11_gram254_right := by decide +kernel

private def box36647_11_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram254_left.bind (run row36647Orientation.signs 8 0x5097708380735062874260a1829080a9a09892a6a084a9649864809286a1a06140619041821082a97495a465a2654265a1658194956491646152))).map Grid.toRows)
private def box36647_11_gram255_run0 : Option (Grid 11) := box36647_11_gram255_run0Rows.map Grid.ofRows
private theorem box36647_11_gram255_run0_eq : (box36647_11_gram254_left.bind (run row36647Orientation.signs 8 0x5097708380735062874260a1829080a9a09892a6a084a9649864809286a1a06140619041821082a97495a465a2654265a1658194956491646152)) = box36647_11_gram255_run0 := by decide +kernel

private def box36647_11_gram255_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram255_run0.bind (run row36647Orientation.signs 8 0x5097708380735062874260a1829080a9a09892a6a084a9649864809286a1a06140619041821082a97495))).map Grid.toRows)
private def box36647_11_gram255_run8 : Option (Grid 11) := box36647_11_gram255_run8Rows.map Grid.ofRows
private theorem box36647_11_gram255_run8_eq : (box36647_11_gram255_run0.bind (run row36647Orientation.signs 8 0x5097708380735062874260a1829080a9a09892a6a084a9649864809286a1a06140619041821082a97495)) = box36647_11_gram255_run8 := by decide +kernel

private def box36647_11_gram255_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram255_run8.bind (run row36647Orientation.signs 8 0x5097708380735062874260a1829080a9a09892a6a084a9649864))).map Grid.toRows)
private def box36647_11_gram255_run16 : Option (Grid 11) := box36647_11_gram255_run16Rows.map Grid.ofRows
private theorem box36647_11_gram255_run16_eq : (box36647_11_gram255_run8.bind (run row36647Orientation.signs 8 0x5097708380735062874260a1829080a9a09892a6a084a9649864)) = box36647_11_gram255_run16 := by decide +kernel

private def box36647_11_gram255_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram255_run16.bind (run row36647Orientation.signs 5 0x50977083807350628742))).map Grid.toRows)
private def box36647_11_gram255_run24 : Option (Grid 11) := box36647_11_gram255_run24Rows.map Grid.ofRows
private theorem box36647_11_gram255_run24_eq : (box36647_11_gram255_run16.bind (run row36647Orientation.signs 5 0x50977083807350628742)) = box36647_11_gram255_run24 := by decide +kernel

private theorem box36647_11_gram255_run : box36647_11_gram254_left.bind (run row36647Orientation.signs 29 0x5097708380735062874260a1829080a9a09892a6a084a9649864809286a1a06140619041821082a97495a465a2654265a1658194956491646152) = box36647_11_gram255_run24 :=
  run_from_eq row36647Orientation.signs 8 21 0x5097708380735062874260a1829080a9a09892a6a084a9649864809286a1a06140619041821082a97495a465a2654265a1658194956491646152 box36647_11_gram255_run0_eq (run_from_eq row36647Orientation.signs 8 13 0x5097708380735062874260a1829080a9a09892a6a084a9649864809286a1a06140619041821082a97495 box36647_11_gram255_run8_eq (run_from_eq row36647Orientation.signs 8 5 0x5097708380735062874260a1829080a9a09892a6a084a9649864 box36647_11_gram255_run16_eq (box36647_11_gram255_run24_eq)))

def box36647_11_gram255 : Tree 11 := .close 29 0x5097708380735062874260a1829080a9a09892a6a084a9649864809286a1a06140619041821082a97495a465a2654265a1658194956491646152
private theorem box36647_11_gram255_checked : box36647_11_gram255.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram254_left = true :=
  Tree.checkToFrom_close_eq box36647_11_gram255_run (by decide +kernel)

private def box36647_11_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram254_right.bind (run row36647Orientation.signs 8 0xa120a098a084a964a061806140619041a465a265a1652165916461526052))).map Grid.toRows)
private def box36647_11_gram256_run0 : Option (Grid 11) := box36647_11_gram256_run0Rows.map Grid.ofRows
private theorem box36647_11_gram256_run0_eq : (box36647_11_gram254_right.bind (run row36647Orientation.signs 8 0xa120a098a084a964a061806140619041a465a265a1652165916461526052)) = box36647_11_gram256_run0 := by decide +kernel

private def box36647_11_gram256_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram256_run0.bind (run row36647Orientation.signs 7 0xa120a098a084a964a06180614061))).map Grid.toRows)
private def box36647_11_gram256_run8 : Option (Grid 11) := box36647_11_gram256_run8Rows.map Grid.ofRows
private theorem box36647_11_gram256_run8_eq : (box36647_11_gram256_run0.bind (run row36647Orientation.signs 7 0xa120a098a084a964a06180614061)) = box36647_11_gram256_run8 := by decide +kernel

private theorem box36647_11_gram256_run : box36647_11_gram254_right.bind (run row36647Orientation.signs 15 0xa120a098a084a964a061806140619041a465a265a1652165916461526052) = box36647_11_gram256_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0xa120a098a084a964a061806140619041a465a265a1652165916461526052 box36647_11_gram256_run0_eq (box36647_11_gram256_run8_eq)

def box36647_11_gram256 : Tree 11 := .close 15 0xa120a098a084a964a061806140619041a465a265a1652165916461526052
private theorem box36647_11_gram256_checked : box36647_11_gram256.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram254_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram256_run (by decide +kernel)

def box36647_11_gram254 : Tree 11 := .split 16 0x986481648061406186a48194a96492544052a465426540656194986495649164 5 6 (112041907122222) box36647_11_gram255 box36647_11_gram256
private theorem box36647_11_gram254_checked : box36647_11_gram254.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram250_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram254_run box36647_11_gram254_left_eq box36647_11_gram254_right_eq box36647_11_gram255_checked box36647_11_gram256_checked

def box36647_11_gram250 : Tree 11 := .split 3 0x82a660525041 4 6 (-161947168607979) box36647_11_gram251 box36647_11_gram254
private theorem box36647_11_gram250_checked : box36647_11_gram250.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram249_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram250_run box36647_11_gram250_left_eq box36647_11_gram250_right_eq box36647_11_gram251_checked box36647_11_gram254_checked

private def box36647_11_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram249_right.bind (run row36647Orientation.signs 8 0x6052506160524051502186a42154426561544251))).map Grid.toRows)
private def box36647_11_gram257_run0 : Option (Grid 11) := box36647_11_gram257_run0Rows.map Grid.ofRows
private theorem box36647_11_gram257_run0_eq : (box36647_11_gram249_right.bind (run row36647Orientation.signs 8 0x6052506160524051502186a42154426561544251)) = box36647_11_gram257_run0 := by decide +kernel

private def box36647_11_gram257_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram257_run0.bind (run row36647Orientation.signs 2 0x60525061))).map Grid.toRows)
private def box36647_11_gram257_run8 : Option (Grid 11) := box36647_11_gram257_run8Rows.map Grid.ofRows
private theorem box36647_11_gram257_run8_eq : (box36647_11_gram257_run0.bind (run row36647Orientation.signs 2 0x60525061)) = box36647_11_gram257_run8 := by decide +kernel

private theorem box36647_11_gram257_run : box36647_11_gram249_right.bind (run row36647Orientation.signs 10 0x6052506160524051502186a42154426561544251) = box36647_11_gram257_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x6052506160524051502186a42154426561544251 box36647_11_gram257_run0_eq (box36647_11_gram257_run8_eq)

private def box36647_11_gram257_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram257_run8 0 0 4 6 (-161947168607979) false).map Grid.toRows)
private def box36647_11_gram257_left : Option (Grid 11) := box36647_11_gram257_leftRows.map Grid.ofRows
private theorem box36647_11_gram257_left_eq : splitChild? row36647Orientation.signs box36647_11_gram257_run8 0 0 4 6 (-161947168607979) false = box36647_11_gram257_left := by decide +kernel

private def box36647_11_gram257_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram257_run8 0 0 4 6 (-161947168607979) true).map Grid.toRows)
private def box36647_11_gram257_right : Option (Grid 11) := box36647_11_gram257_rightRows.map Grid.ofRows
private theorem box36647_11_gram257_right_eq : splitChild? row36647Orientation.signs box36647_11_gram257_run8 0 0 4 6 (-161947168607979) true = box36647_11_gram257_right := by decide +kernel

private def box36647_11_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram257_left.bind (run row36647Orientation.signs 5 0x85a686a49864a4658694))).map Grid.toRows)
private def box36647_11_gram258_run0 : Option (Grid 11) := box36647_11_gram258_run0Rows.map Grid.ofRows
private theorem box36647_11_gram258_run0_eq : (box36647_11_gram257_left.bind (run row36647Orientation.signs 5 0x85a686a49864a4658694)) = box36647_11_gram258_run0 := by decide +kernel

private theorem box36647_11_gram258_run : box36647_11_gram257_left.bind (run row36647Orientation.signs 5 0x85a686a49864a4658694) = box36647_11_gram258_run0 :=
  box36647_11_gram258_run0_eq

private def box36647_11_gram258_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram258_run0 0 0 5 6 (112041907122222) false).map Grid.toRows)
private def box36647_11_gram258_left : Option (Grid 11) := box36647_11_gram258_leftRows.map Grid.ofRows
private theorem box36647_11_gram258_left_eq : splitChild? row36647Orientation.signs box36647_11_gram258_run0 0 0 5 6 (112041907122222) false = box36647_11_gram258_left := by decide +kernel

private def box36647_11_gram258_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram258_run0 0 0 5 6 (112041907122222) true).map Grid.toRows)
private def box36647_11_gram258_right : Option (Grid 11) := box36647_11_gram258_rightRows.map Grid.ofRows
private theorem box36647_11_gram258_right_eq : splitChild? row36647Orientation.signs box36647_11_gram258_run0 0 0 5 6 (112041907122222) true = box36647_11_gram258_right := by decide +kernel

private def box36647_11_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram258_left.bind (run row36647Orientation.signs 8 0x84a2a482823082a992a6a9843274a964986492547254438286a18061821082a681a67495a465a2654265a1658065819495648564916486546154615260525061))).map Grid.toRows)
private def box36647_11_gram259_run0 : Option (Grid 11) := box36647_11_gram259_run0Rows.map Grid.ofRows
private theorem box36647_11_gram259_run0_eq : (box36647_11_gram258_left.bind (run row36647Orientation.signs 8 0x84a2a482823082a992a6a9843274a964986492547254438286a18061821082a681a67495a465a2654265a1658065819495648564916486546154615260525061)) = box36647_11_gram259_run0 := by decide +kernel

private def box36647_11_gram259_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram259_run0.bind (run row36647Orientation.signs 8 0x84a2a482823082a992a6a9843274a964986492547254438286a18061821082a681a67495a465a2654265a16580658194))).map Grid.toRows)
private def box36647_11_gram259_run8 : Option (Grid 11) := box36647_11_gram259_run8Rows.map Grid.ofRows
private theorem box36647_11_gram259_run8_eq : (box36647_11_gram259_run0.bind (run row36647Orientation.signs 8 0x84a2a482823082a992a6a9843274a964986492547254438286a18061821082a681a67495a465a2654265a16580658194)) = box36647_11_gram259_run8 := by decide +kernel

private def box36647_11_gram259_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram259_run8.bind (run row36647Orientation.signs 8 0x84a2a482823082a992a6a9843274a964986492547254438286a18061821082a6))).map Grid.toRows)
private def box36647_11_gram259_run16 : Option (Grid 11) := box36647_11_gram259_run16Rows.map Grid.ofRows
private theorem box36647_11_gram259_run16_eq : (box36647_11_gram259_run8.bind (run row36647Orientation.signs 8 0x84a2a482823082a992a6a9843274a964986492547254438286a18061821082a6)) = box36647_11_gram259_run16 := by decide +kernel

private def box36647_11_gram259_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram259_run16.bind (run row36647Orientation.signs 8 0x84a2a482823082a992a6a9843274a964))).map Grid.toRows)
private def box36647_11_gram259_run24 : Option (Grid 11) := box36647_11_gram259_run24Rows.map Grid.ofRows
private theorem box36647_11_gram259_run24_eq : (box36647_11_gram259_run16.bind (run row36647Orientation.signs 8 0x84a2a482823082a992a6a9843274a964)) = box36647_11_gram259_run24 := by decide +kernel

private theorem box36647_11_gram259_run : box36647_11_gram258_left.bind (run row36647Orientation.signs 32 0x84a2a482823082a992a6a9843274a964986492547254438286a18061821082a681a67495a465a2654265a1658065819495648564916486546154615260525061) = box36647_11_gram259_run24 :=
  run_from_eq row36647Orientation.signs 8 24 0x84a2a482823082a992a6a9843274a964986492547254438286a18061821082a681a67495a465a2654265a1658065819495648564916486546154615260525061 box36647_11_gram259_run0_eq (run_from_eq row36647Orientation.signs 8 16 0x84a2a482823082a992a6a9843274a964986492547254438286a18061821082a681a67495a465a2654265a16580658194 box36647_11_gram259_run8_eq (run_from_eq row36647Orientation.signs 8 8 0x84a2a482823082a992a6a9843274a964986492547254438286a18061821082a6 box36647_11_gram259_run16_eq (box36647_11_gram259_run24_eq)))

def box36647_11_gram259 : Tree 11 := .close 32 0x84a2a482823082a992a6a9843274a964986492547254438286a18061821082a681a67495a465a2654265a1658065819495648564916486546154615260525061
private theorem box36647_11_gram259_checked : box36647_11_gram259.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram258_left = true :=
  Tree.checkToFrom_close_eq box36647_11_gram259_run (by decide +kernel)

private def box36647_11_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram258_right.bind (run row36647Orientation.signs 8 0x70424081745181207120821082a681a68065725470838742854286a1806150615021821085a682a681a67495a2654265a165216580658194956491646154615260525061))).map Grid.toRows)
private def box36647_11_gram260_run0 : Option (Grid 11) := box36647_11_gram260_run0Rows.map Grid.ofRows
private theorem box36647_11_gram260_run0_eq : (box36647_11_gram258_right.bind (run row36647Orientation.signs 8 0x70424081745181207120821082a681a68065725470838742854286a1806150615021821085a682a681a67495a2654265a165216580658194956491646154615260525061)) = box36647_11_gram260_run0 := by decide +kernel

private def box36647_11_gram260_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram260_run0.bind (run row36647Orientation.signs 8 0x70424081745181207120821082a681a68065725470838742854286a1806150615021821085a682a681a67495a2654265a1652165))).map Grid.toRows)
private def box36647_11_gram260_run8 : Option (Grid 11) := box36647_11_gram260_run8Rows.map Grid.ofRows
private theorem box36647_11_gram260_run8_eq : (box36647_11_gram260_run0.bind (run row36647Orientation.signs 8 0x70424081745181207120821082a681a68065725470838742854286a1806150615021821085a682a681a67495a2654265a1652165)) = box36647_11_gram260_run8 := by decide +kernel

private def box36647_11_gram260_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram260_run8.bind (run row36647Orientation.signs 8 0x70424081745181207120821082a681a68065725470838742854286a18061506150218210))).map Grid.toRows)
private def box36647_11_gram260_run16 : Option (Grid 11) := box36647_11_gram260_run16Rows.map Grid.ofRows
private theorem box36647_11_gram260_run16_eq : (box36647_11_gram260_run8.bind (run row36647Orientation.signs 8 0x70424081745181207120821082a681a68065725470838742854286a18061506150218210)) = box36647_11_gram260_run16 := by decide +kernel

private def box36647_11_gram260_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram260_run16.bind (run row36647Orientation.signs 8 0x70424081745181207120821082a681a680657254))).map Grid.toRows)
private def box36647_11_gram260_run24 : Option (Grid 11) := box36647_11_gram260_run24Rows.map Grid.ofRows
private theorem box36647_11_gram260_run24_eq : (box36647_11_gram260_run16.bind (run row36647Orientation.signs 8 0x70424081745181207120821082a681a680657254)) = box36647_11_gram260_run24 := by decide +kernel

private def box36647_11_gram260_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram260_run24.bind (run row36647Orientation.signs 2 0x70424081))).map Grid.toRows)
private def box36647_11_gram260_run32 : Option (Grid 11) := box36647_11_gram260_run32Rows.map Grid.ofRows
private theorem box36647_11_gram260_run32_eq : (box36647_11_gram260_run24.bind (run row36647Orientation.signs 2 0x70424081)) = box36647_11_gram260_run32 := by decide +kernel

private theorem box36647_11_gram260_run : box36647_11_gram258_right.bind (run row36647Orientation.signs 34 0x70424081745181207120821082a681a68065725470838742854286a1806150615021821085a682a681a67495a2654265a165216580658194956491646154615260525061) = box36647_11_gram260_run32 :=
  run_from_eq row36647Orientation.signs 8 26 0x70424081745181207120821082a681a68065725470838742854286a1806150615021821085a682a681a67495a2654265a165216580658194956491646154615260525061 box36647_11_gram260_run0_eq (run_from_eq row36647Orientation.signs 8 18 0x70424081745181207120821082a681a68065725470838742854286a1806150615021821085a682a681a67495a2654265a1652165 box36647_11_gram260_run8_eq (run_from_eq row36647Orientation.signs 8 10 0x70424081745181207120821082a681a68065725470838742854286a18061506150218210 box36647_11_gram260_run16_eq (run_from_eq row36647Orientation.signs 8 2 0x70424081745181207120821082a681a680657254 box36647_11_gram260_run24_eq (box36647_11_gram260_run32_eq))))

def box36647_11_gram260 : Tree 11 := .close 34 0x70424081745181207120821082a681a68065725470838742854286a1806150615021821085a682a681a67495a2654265a165216580658194956491646154615260525061
private theorem box36647_11_gram260_checked : box36647_11_gram260.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram258_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram260_run (by decide +kernel)

def box36647_11_gram258 : Tree 11 := .split 5 0x85a686a49864a4658694 5 6 (112041907122222) box36647_11_gram259 box36647_11_gram260
private theorem box36647_11_gram258_checked : box36647_11_gram258.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram257_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram258_run box36647_11_gram258_left_eq box36647_11_gram258_right_eq box36647_11_gram259_checked box36647_11_gram260_checked

private def box36647_11_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram257_right.bind (run row36647Orientation.signs 8 0x60736372605263a170515041312050977694a384328470838273807374924382637243728072407287427651745190413270712082a9986472547154708382737492874286a18061821082a980a982a674958194a96498648164925472549154a452605286a1a06180615061954190416041a02174954265a165216586a481949864956491646154))).map Grid.toRows)
private def box36647_11_gram261_run0 : Option (Grid 11) := box36647_11_gram261_run0Rows.map Grid.ofRows
private theorem box36647_11_gram261_run0_eq : (box36647_11_gram257_right.bind (run row36647Orientation.signs 8 0x60736372605263a170515041312050977694a384328470838273807374924382637243728072407287427651745190413270712082a9986472547154708382737492874286a18061821082a980a982a674958194a96498648164925472549154a452605286a1a06180615061954190416041a02174954265a165216586a481949864956491646154)) = box36647_11_gram261_run0 := by decide +kernel

private def box36647_11_gram261_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram261_run0.bind (run row36647Orientation.signs 8 0x60736372605263a170515041312050977694a384328470838273807374924382637243728072407287427651745190413270712082a9986472547154708382737492874286a18061821082a980a982a674958194a96498648164925472549154a452605286a1a06180615061954190416041a02174954265))).map Grid.toRows)
private def box36647_11_gram261_run8 : Option (Grid 11) := box36647_11_gram261_run8Rows.map Grid.ofRows
private theorem box36647_11_gram261_run8_eq : (box36647_11_gram261_run0.bind (run row36647Orientation.signs 8 0x60736372605263a170515041312050977694a384328470838273807374924382637243728072407287427651745190413270712082a9986472547154708382737492874286a18061821082a980a982a674958194a96498648164925472549154a452605286a1a06180615061954190416041a02174954265)) = box36647_11_gram261_run8 := by decide +kernel

private def box36647_11_gram261_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram261_run8.bind (run row36647Orientation.signs 8 0x60736372605263a170515041312050977694a384328470838273807374924382637243728072407287427651745190413270712082a9986472547154708382737492874286a18061821082a980a982a674958194a96498648164925472549154a452605286a1a061))).map Grid.toRows)
private def box36647_11_gram261_run16 : Option (Grid 11) := box36647_11_gram261_run16Rows.map Grid.ofRows
private theorem box36647_11_gram261_run16_eq : (box36647_11_gram261_run8.bind (run row36647Orientation.signs 8 0x60736372605263a170515041312050977694a384328470838273807374924382637243728072407287427651745190413270712082a9986472547154708382737492874286a18061821082a980a982a674958194a96498648164925472549154a452605286a1a061)) = box36647_11_gram261_run16 := by decide +kernel

private def box36647_11_gram261_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram261_run16.bind (run row36647Orientation.signs 8 0x60736372605263a170515041312050977694a384328470838273807374924382637243728072407287427651745190413270712082a9986472547154708382737492874286a18061821082a980a982a674958194a9649864))).map Grid.toRows)
private def box36647_11_gram261_run24 : Option (Grid 11) := box36647_11_gram261_run24Rows.map Grid.ofRows
private theorem box36647_11_gram261_run24_eq : (box36647_11_gram261_run16.bind (run row36647Orientation.signs 8 0x60736372605263a170515041312050977694a384328470838273807374924382637243728072407287427651745190413270712082a9986472547154708382737492874286a18061821082a980a982a674958194a9649864)) = box36647_11_gram261_run24 := by decide +kernel

private def box36647_11_gram261_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram261_run24.bind (run row36647Orientation.signs 8 0x60736372605263a170515041312050977694a384328470838273807374924382637243728072407287427651745190413270712082a9986472547154708382737492874286a18061))).map Grid.toRows)
private def box36647_11_gram261_run32 : Option (Grid 11) := box36647_11_gram261_run32Rows.map Grid.ofRows
private theorem box36647_11_gram261_run32_eq : (box36647_11_gram261_run24.bind (run row36647Orientation.signs 8 0x60736372605263a170515041312050977694a384328470838273807374924382637243728072407287427651745190413270712082a9986472547154708382737492874286a18061)) = box36647_11_gram261_run32 := by decide +kernel

private def box36647_11_gram261_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram261_run32.bind (run row36647Orientation.signs 8 0x60736372605263a170515041312050977694a384328470838273807374924382637243728072407287427651745190413270712082a99864))).map Grid.toRows)
private def box36647_11_gram261_run40 : Option (Grid 11) := box36647_11_gram261_run40Rows.map Grid.ofRows
private theorem box36647_11_gram261_run40_eq : (box36647_11_gram261_run32.bind (run row36647Orientation.signs 8 0x60736372605263a170515041312050977694a384328470838273807374924382637243728072407287427651745190413270712082a99864)) = box36647_11_gram261_run40 := by decide +kernel

private def box36647_11_gram261_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram261_run40.bind (run row36647Orientation.signs 8 0x60736372605263a170515041312050977694a3843284708382738073749243826372437280724072))).map Grid.toRows)
private def box36647_11_gram261_run48 : Option (Grid 11) := box36647_11_gram261_run48Rows.map Grid.ofRows
private theorem box36647_11_gram261_run48_eq : (box36647_11_gram261_run40.bind (run row36647Orientation.signs 8 0x60736372605263a170515041312050977694a3843284708382738073749243826372437280724072)) = box36647_11_gram261_run48 := by decide +kernel

private def box36647_11_gram261_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram261_run48.bind (run row36647Orientation.signs 8 0x60736372605263a170515041312050977694a38432847083))).map Grid.toRows)
private def box36647_11_gram261_run56 : Option (Grid 11) := box36647_11_gram261_run56Rows.map Grid.ofRows
private theorem box36647_11_gram261_run56_eq : (box36647_11_gram261_run48.bind (run row36647Orientation.signs 8 0x60736372605263a170515041312050977694a38432847083)) = box36647_11_gram261_run56 := by decide +kernel

private def box36647_11_gram261_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram261_run56.bind (run row36647Orientation.signs 4 0x60736372605263a1))).map Grid.toRows)
private def box36647_11_gram261_run64 : Option (Grid 11) := box36647_11_gram261_run64Rows.map Grid.ofRows
private theorem box36647_11_gram261_run64_eq : (box36647_11_gram261_run56.bind (run row36647Orientation.signs 4 0x60736372605263a1)) = box36647_11_gram261_run64 := by decide +kernel

private theorem box36647_11_gram261_run : box36647_11_gram257_right.bind (run row36647Orientation.signs 68 0x60736372605263a170515041312050977694a384328470838273807374924382637243728072407287427651745190413270712082a9986472547154708382737492874286a18061821082a980a982a674958194a96498648164925472549154a452605286a1a06180615061954190416041a02174954265a165216586a481949864956491646154) = box36647_11_gram261_run64 :=
  run_from_eq row36647Orientation.signs 8 60 0x60736372605263a170515041312050977694a384328470838273807374924382637243728072407287427651745190413270712082a9986472547154708382737492874286a18061821082a980a982a674958194a96498648164925472549154a452605286a1a06180615061954190416041a02174954265a165216586a481949864956491646154 box36647_11_gram261_run0_eq (run_from_eq row36647Orientation.signs 8 52 0x60736372605263a170515041312050977694a384328470838273807374924382637243728072407287427651745190413270712082a9986472547154708382737492874286a18061821082a980a982a674958194a96498648164925472549154a452605286a1a06180615061954190416041a02174954265 box36647_11_gram261_run8_eq (run_from_eq row36647Orientation.signs 8 44 0x60736372605263a170515041312050977694a384328470838273807374924382637243728072407287427651745190413270712082a9986472547154708382737492874286a18061821082a980a982a674958194a96498648164925472549154a452605286a1a061 box36647_11_gram261_run16_eq (run_from_eq row36647Orientation.signs 8 36 0x60736372605263a170515041312050977694a384328470838273807374924382637243728072407287427651745190413270712082a9986472547154708382737492874286a18061821082a980a982a674958194a9649864 box36647_11_gram261_run24_eq (run_from_eq row36647Orientation.signs 8 28 0x60736372605263a170515041312050977694a384328470838273807374924382637243728072407287427651745190413270712082a9986472547154708382737492874286a18061 box36647_11_gram261_run32_eq (run_from_eq row36647Orientation.signs 8 20 0x60736372605263a170515041312050977694a384328470838273807374924382637243728072407287427651745190413270712082a99864 box36647_11_gram261_run40_eq (run_from_eq row36647Orientation.signs 8 12 0x60736372605263a170515041312050977694a3843284708382738073749243826372437280724072 box36647_11_gram261_run48_eq (run_from_eq row36647Orientation.signs 8 4 0x60736372605263a170515041312050977694a38432847083 box36647_11_gram261_run56_eq (box36647_11_gram261_run64_eq))))))))

def box36647_11_gram261 : Tree 11 := .close 68 0x60736372605263a170515041312050977694a384328470838273807374924382637243728072407287427651745190413270712082a9986472547154708382737492874286a18061821082a980a982a674958194a96498648164925472549154a452605286a1a06180615061954190416041a02174954265a165216586a481949864956491646154
private theorem box36647_11_gram261_checked : box36647_11_gram261.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram257_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram261_run (by decide +kernel)

def box36647_11_gram257 : Tree 11 := .split 10 0x6052506160524051502186a42154426561544251 4 6 (-161947168607979) box36647_11_gram258 box36647_11_gram261
private theorem box36647_11_gram257_checked : box36647_11_gram257.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram249_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram257_run box36647_11_gram257_left_eq box36647_11_gram257_right_eq box36647_11_gram258_checked box36647_11_gram261_checked

def box36647_11_gram249 : Tree 11 := .split 9 0xa05250615021615243a8a465a26521656152 4 5 (12231384150709) box36647_11_gram250 box36647_11_gram257
private theorem box36647_11_gram249_checked : box36647_11_gram249.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram248_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram249_run box36647_11_gram249_left_eq box36647_11_gram249_right_eq box36647_11_gram250_checked box36647_11_gram257_checked

private def box36647_11_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram248_right.bind (run row36647Orientation.signs 5 0x43a821a6a465a2654265))).map Grid.toRows)
private def box36647_11_gram262_run0 : Option (Grid 11) := box36647_11_gram262_run0Rows.map Grid.ofRows
private theorem box36647_11_gram262_run0_eq : (box36647_11_gram248_right.bind (run row36647Orientation.signs 5 0x43a821a6a465a2654265)) = box36647_11_gram262_run0 := by decide +kernel

private theorem box36647_11_gram262_run : box36647_11_gram248_right.bind (run row36647Orientation.signs 5 0x43a821a6a465a2654265) = box36647_11_gram262_run0 :=
  box36647_11_gram262_run0_eq

private def box36647_11_gram262_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram262_run0 0 0 4 5 (12231384150709) false).map Grid.toRows)
private def box36647_11_gram262_left : Option (Grid 11) := box36647_11_gram262_leftRows.map Grid.ofRows
private theorem box36647_11_gram262_left_eq : splitChild? row36647Orientation.signs box36647_11_gram262_run0 0 0 4 5 (12231384150709) false = box36647_11_gram262_left := by decide +kernel

private def box36647_11_gram262_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram262_run0 0 0 4 5 (12231384150709) true).map Grid.toRows)
private def box36647_11_gram262_right : Option (Grid 11) := box36647_11_gram262_rightRows.map Grid.ofRows
private theorem box36647_11_gram262_right_eq : splitChild? row36647Orientation.signs box36647_11_gram262_run0 0 0 4 5 (12231384150709) true = box36647_11_gram262_right := by decide +kernel

private def box36647_11_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram262_left.bind (run row36647Orientation.signs 5 0x61526052425140515041))).map Grid.toRows)
private def box36647_11_gram263_run0 : Option (Grid 11) := box36647_11_gram263_run0Rows.map Grid.ofRows
private theorem box36647_11_gram263_run0_eq : (box36647_11_gram262_left.bind (run row36647Orientation.signs 5 0x61526052425140515041)) = box36647_11_gram263_run0 := by decide +kernel

private theorem box36647_11_gram263_run : box36647_11_gram262_left.bind (run row36647Orientation.signs 5 0x61526052425140515041) = box36647_11_gram263_run0 :=
  box36647_11_gram263_run0_eq

private def box36647_11_gram263_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram263_run0 0 0 4 6 (-161947168607979) false).map Grid.toRows)
private def box36647_11_gram263_left : Option (Grid 11) := box36647_11_gram263_leftRows.map Grid.ofRows
private theorem box36647_11_gram263_left_eq : splitChild? row36647Orientation.signs box36647_11_gram263_run0 0 0 4 6 (-161947168607979) false = box36647_11_gram263_left := by decide +kernel

private def box36647_11_gram263_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram263_run0 0 0 4 6 (-161947168607979) true).map Grid.toRows)
private def box36647_11_gram263_right : Option (Grid 11) := box36647_11_gram263_rightRows.map Grid.ofRows
private theorem box36647_11_gram263_right_eq : splitChild? row36647Orientation.signs box36647_11_gram263_run0 0 0 4 6 (-161947168607979) true = box36647_11_gram263_right := by decide +kernel

private def box36647_11_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram263_left.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a6865485a6865485a6856486a4869461949164))).map Grid.toRows)
private def box36647_11_gram264_run0 : Option (Grid 11) := box36647_11_gram264_run0Rows.map Grid.ofRows
private theorem box36647_11_gram264_run0_eq : (box36647_11_gram263_left.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a6865485a6865485a6856486a4869461949164)) = box36647_11_gram264_run0 := by decide +kernel

private def box36647_11_gram264_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram264_run0.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a68654))).map Grid.toRows)
private def box36647_11_gram264_run8 : Option (Grid 11) := box36647_11_gram264_run8Rows.map Grid.ofRows
private theorem box36647_11_gram264_run8_eq : (box36647_11_gram264_run0.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a68654)) = box36647_11_gram264_run8 := by decide +kernel

private def box36647_11_gram264_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram264_run8.bind (run row36647Orientation.signs 2 0x85a68654))).map Grid.toRows)
private def box36647_11_gram264_run16 : Option (Grid 11) := box36647_11_gram264_run16Rows.map Grid.ofRows
private theorem box36647_11_gram264_run16_eq : (box36647_11_gram264_run8.bind (run row36647Orientation.signs 2 0x85a68654)) = box36647_11_gram264_run16 := by decide +kernel

private theorem box36647_11_gram264_run : box36647_11_gram263_left.bind (run row36647Orientation.signs 18 0x85a6865485a6865485a6865485a6865485a6865485a6865485a6856486a4869461949164) = box36647_11_gram264_run16 :=
  run_from_eq row36647Orientation.signs 8 10 0x85a6865485a6865485a6865485a6865485a6865485a6865485a6856486a4869461949164 box36647_11_gram264_run0_eq (run_from_eq row36647Orientation.signs 8 2 0x85a6865485a6865485a6865485a6865485a68654 box36647_11_gram264_run8_eq (box36647_11_gram264_run16_eq))

private def box36647_11_gram264_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram264_run16 0 0 5 6 (136994537865100) false).map Grid.toRows)
private def box36647_11_gram264_left : Option (Grid 11) := box36647_11_gram264_leftRows.map Grid.ofRows
private theorem box36647_11_gram264_left_eq : splitChild? row36647Orientation.signs box36647_11_gram264_run16 0 0 5 6 (136994537865100) false = box36647_11_gram264_left := by decide +kernel

private def box36647_11_gram264_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram264_run16 0 0 5 6 (136994537865100) true).map Grid.toRows)
private def box36647_11_gram264_right : Option (Grid 11) := box36647_11_gram264_rightRows.map Grid.ofRows
private theorem box36647_11_gram264_right_eq : splitChild? row36647Orientation.signs box36647_11_gram264_run16 0 0 5 6 (136994537865100) true = box36647_11_gram264_right := by decide +kernel

private def box36647_11_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram264_left.bind (run row36647Orientation.signs 8 0xa982823092a63274a964925472544382821082a681a67495a465a2654265a1652165806581949864956485649164865461525061))).map Grid.toRows)
private def box36647_11_gram265_run0 : Option (Grid 11) := box36647_11_gram265_run0Rows.map Grid.ofRows
private theorem box36647_11_gram265_run0_eq : (box36647_11_gram264_left.bind (run row36647Orientation.signs 8 0xa982823092a63274a964925472544382821082a681a67495a465a2654265a1652165806581949864956485649164865461525061)) = box36647_11_gram265_run0 := by decide +kernel

private def box36647_11_gram265_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram265_run0.bind (run row36647Orientation.signs 8 0xa982823092a63274a964925472544382821082a681a67495a465a2654265a16521658065))).map Grid.toRows)
private def box36647_11_gram265_run8 : Option (Grid 11) := box36647_11_gram265_run8Rows.map Grid.ofRows
private theorem box36647_11_gram265_run8_eq : (box36647_11_gram265_run0.bind (run row36647Orientation.signs 8 0xa982823092a63274a964925472544382821082a681a67495a465a2654265a16521658065)) = box36647_11_gram265_run8 := by decide +kernel

private def box36647_11_gram265_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram265_run8.bind (run row36647Orientation.signs 8 0xa982823092a63274a964925472544382821082a6))).map Grid.toRows)
private def box36647_11_gram265_run16 : Option (Grid 11) := box36647_11_gram265_run16Rows.map Grid.ofRows
private theorem box36647_11_gram265_run16_eq : (box36647_11_gram265_run8.bind (run row36647Orientation.signs 8 0xa982823092a63274a964925472544382821082a6)) = box36647_11_gram265_run16 := by decide +kernel

private def box36647_11_gram265_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram265_run16.bind (run row36647Orientation.signs 2 0xa9828230))).map Grid.toRows)
private def box36647_11_gram265_run24 : Option (Grid 11) := box36647_11_gram265_run24Rows.map Grid.ofRows
private theorem box36647_11_gram265_run24_eq : (box36647_11_gram265_run16.bind (run row36647Orientation.signs 2 0xa9828230)) = box36647_11_gram265_run24 := by decide +kernel

private theorem box36647_11_gram265_run : box36647_11_gram264_left.bind (run row36647Orientation.signs 26 0xa982823092a63274a964925472544382821082a681a67495a465a2654265a1652165806581949864956485649164865461525061) = box36647_11_gram265_run24 :=
  run_from_eq row36647Orientation.signs 8 18 0xa982823092a63274a964925472544382821082a681a67495a465a2654265a1652165806581949864956485649164865461525061 box36647_11_gram265_run0_eq (run_from_eq row36647Orientation.signs 8 10 0xa982823092a63274a964925472544382821082a681a67495a465a2654265a16521658065 box36647_11_gram265_run8_eq (run_from_eq row36647Orientation.signs 8 2 0xa982823092a63274a964925472544382821082a6 box36647_11_gram265_run16_eq (box36647_11_gram265_run24_eq)))

def box36647_11_gram265 : Tree 11 := .close 26 0xa982823092a63274a964925472544382821082a681a67495a465a2654265a1652165806581949864956485649164865461525061
private theorem box36647_11_gram265_checked : box36647_11_gram265.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram264_left = true :=
  Tree.checkToFrom_close_eq box36647_11_gram265_run (by decide +kernel)

private def box36647_11_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram264_right.bind (run row36647Orientation.signs 8 0x42a842858254827332708720821082a985a680659854865481547083876085a692a68065a984a96486547654925470838742506185a682a67495a465a26542652165806595648654506260528230))).map Grid.toRows)
private def box36647_11_gram266_run0 : Option (Grid 11) := box36647_11_gram266_run0Rows.map Grid.ofRows
private theorem box36647_11_gram266_run0_eq : (box36647_11_gram264_right.bind (run row36647Orientation.signs 8 0x42a842858254827332708720821082a985a680659854865481547083876085a692a68065a984a96486547654925470838742506185a682a67495a465a26542652165806595648654506260528230)) = box36647_11_gram266_run0 := by decide +kernel

private def box36647_11_gram266_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram266_run0.bind (run row36647Orientation.signs 8 0x42a842858254827332708720821082a985a680659854865481547083876085a692a68065a984a96486547654925470838742506185a682a67495a465a265))).map Grid.toRows)
private def box36647_11_gram266_run8 : Option (Grid 11) := box36647_11_gram266_run8Rows.map Grid.ofRows
private theorem box36647_11_gram266_run8_eq : (box36647_11_gram266_run0.bind (run row36647Orientation.signs 8 0x42a842858254827332708720821082a985a680659854865481547083876085a692a68065a984a96486547654925470838742506185a682a67495a465a265)) = box36647_11_gram266_run8 := by decide +kernel

private def box36647_11_gram266_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram266_run8.bind (run row36647Orientation.signs 8 0x42a842858254827332708720821082a985a680659854865481547083876085a692a68065a984a964865476549254))).map Grid.toRows)
private def box36647_11_gram266_run16 : Option (Grid 11) := box36647_11_gram266_run16Rows.map Grid.ofRows
private theorem box36647_11_gram266_run16_eq : (box36647_11_gram266_run8.bind (run row36647Orientation.signs 8 0x42a842858254827332708720821082a985a680659854865481547083876085a692a68065a984a964865476549254)) = box36647_11_gram266_run16 := by decide +kernel

private def box36647_11_gram266_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram266_run16.bind (run row36647Orientation.signs 8 0x42a842858254827332708720821082a985a6806598548654815470838760))).map Grid.toRows)
private def box36647_11_gram266_run24 : Option (Grid 11) := box36647_11_gram266_run24Rows.map Grid.ofRows
private theorem box36647_11_gram266_run24_eq : (box36647_11_gram266_run16.bind (run row36647Orientation.signs 8 0x42a842858254827332708720821082a985a6806598548654815470838760)) = box36647_11_gram266_run24 := by decide +kernel

private def box36647_11_gram266_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram266_run24.bind (run row36647Orientation.signs 7 0x42a8428582548273327087208210))).map Grid.toRows)
private def box36647_11_gram266_run32 : Option (Grid 11) := box36647_11_gram266_run32Rows.map Grid.ofRows
private theorem box36647_11_gram266_run32_eq : (box36647_11_gram266_run24.bind (run row36647Orientation.signs 7 0x42a8428582548273327087208210)) = box36647_11_gram266_run32 := by decide +kernel

private theorem box36647_11_gram266_run : box36647_11_gram264_right.bind (run row36647Orientation.signs 39 0x42a842858254827332708720821082a985a680659854865481547083876085a692a68065a984a96486547654925470838742506185a682a67495a465a26542652165806595648654506260528230) = box36647_11_gram266_run32 :=
  run_from_eq row36647Orientation.signs 8 31 0x42a842858254827332708720821082a985a680659854865481547083876085a692a68065a984a96486547654925470838742506185a682a67495a465a26542652165806595648654506260528230 box36647_11_gram266_run0_eq (run_from_eq row36647Orientation.signs 8 23 0x42a842858254827332708720821082a985a680659854865481547083876085a692a68065a984a96486547654925470838742506185a682a67495a465a265 box36647_11_gram266_run8_eq (run_from_eq row36647Orientation.signs 8 15 0x42a842858254827332708720821082a985a680659854865481547083876085a692a68065a984a964865476549254 box36647_11_gram266_run16_eq (run_from_eq row36647Orientation.signs 8 7 0x42a842858254827332708720821082a985a6806598548654815470838760 box36647_11_gram266_run24_eq (box36647_11_gram266_run32_eq))))

def box36647_11_gram266 : Tree 11 := .close 39 0x42a842858254827332708720821082a985a680659854865481547083876085a692a68065a984a96486547654925470838742506185a682a67495a465a26542652165806595648654506260528230
private theorem box36647_11_gram266_checked : box36647_11_gram266.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram264_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram266_run (by decide +kernel)

def box36647_11_gram264 : Tree 11 := .split 18 0x85a6865485a6865485a6865485a6865485a6865485a6865485a6856486a4869461949164 5 6 (136994537865100) box36647_11_gram265 box36647_11_gram266
private theorem box36647_11_gram264_checked : box36647_11_gram264.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram263_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram264_run box36647_11_gram264_left_eq box36647_11_gram264_right_eq box36647_11_gram265_checked box36647_11_gram266_checked

private def box36647_11_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram263_right.bind (run row36647Orientation.signs 8 0x42109864406186a4615240525061a4654265216561949164))).map Grid.toRows)
private def box36647_11_gram267_run0 : Option (Grid 11) := box36647_11_gram267_run0Rows.map Grid.ofRows
private theorem box36647_11_gram267_run0_eq : (box36647_11_gram263_right.bind (run row36647Orientation.signs 8 0x42109864406186a4615240525061a4654265216561949164)) = box36647_11_gram267_run0 := by decide +kernel

private def box36647_11_gram267_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram267_run0.bind (run row36647Orientation.signs 4 0x42109864406186a4))).map Grid.toRows)
private def box36647_11_gram267_run8 : Option (Grid 11) := box36647_11_gram267_run8Rows.map Grid.ofRows
private theorem box36647_11_gram267_run8_eq : (box36647_11_gram267_run0.bind (run row36647Orientation.signs 4 0x42109864406186a4)) = box36647_11_gram267_run8 := by decide +kernel

private theorem box36647_11_gram267_run : box36647_11_gram263_right.bind (run row36647Orientation.signs 12 0x42109864406186a4615240525061a4654265216561949164) = box36647_11_gram267_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0x42109864406186a4615240525061a4654265216561949164 box36647_11_gram267_run0_eq (box36647_11_gram267_run8_eq)

private def box36647_11_gram267_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram267_run8 0 0 5 6 (136994537865100) false).map Grid.toRows)
private def box36647_11_gram267_left : Option (Grid 11) := box36647_11_gram267_leftRows.map Grid.ofRows
private theorem box36647_11_gram267_left_eq : splitChild? row36647Orientation.signs box36647_11_gram267_run8 0 0 5 6 (136994537865100) false = box36647_11_gram267_left := by decide +kernel

private def box36647_11_gram267_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram267_run8 0 0 5 6 (136994537865100) true).map Grid.toRows)
private def box36647_11_gram267_right : Option (Grid 11) := box36647_11_gram267_rightRows.map Grid.ofRows
private theorem box36647_11_gram267_right_eq : splitChild? row36647Orientation.signs box36647_11_gram267_run8 0 0 5 6 (136994537865100) true = box36647_11_gram267_right := by decide +kernel

private def box36647_11_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram267_left.bind (run row36647Orientation.signs 8 0xa210a098908686a4a084a9649864a0526052504286a180619041a465a2654265a1652165819491646152))).map Grid.toRows)
private def box36647_11_gram268_run0 : Option (Grid 11) := box36647_11_gram268_run0Rows.map Grid.ofRows
private theorem box36647_11_gram268_run0_eq : (box36647_11_gram267_left.bind (run row36647Orientation.signs 8 0xa210a098908686a4a084a9649864a0526052504286a180619041a465a2654265a1652165819491646152)) = box36647_11_gram268_run0 := by decide +kernel

private def box36647_11_gram268_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram268_run0.bind (run row36647Orientation.signs 8 0xa210a098908686a4a084a9649864a0526052504286a180619041))).map Grid.toRows)
private def box36647_11_gram268_run8 : Option (Grid 11) := box36647_11_gram268_run8Rows.map Grid.ofRows
private theorem box36647_11_gram268_run8_eq : (box36647_11_gram268_run0.bind (run row36647Orientation.signs 8 0xa210a098908686a4a084a9649864a0526052504286a180619041)) = box36647_11_gram268_run8 := by decide +kernel

private def box36647_11_gram268_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram268_run8.bind (run row36647Orientation.signs 5 0xa210a098908686a4a084))).map Grid.toRows)
private def box36647_11_gram268_run16 : Option (Grid 11) := box36647_11_gram268_run16Rows.map Grid.ofRows
private theorem box36647_11_gram268_run16_eq : (box36647_11_gram268_run8.bind (run row36647Orientation.signs 5 0xa210a098908686a4a084)) = box36647_11_gram268_run16 := by decide +kernel

private theorem box36647_11_gram268_run : box36647_11_gram267_left.bind (run row36647Orientation.signs 21 0xa210a098908686a4a084a9649864a0526052504286a180619041a465a2654265a1652165819491646152) = box36647_11_gram268_run16 :=
  run_from_eq row36647Orientation.signs 8 13 0xa210a098908686a4a084a9649864a0526052504286a180619041a465a2654265a1652165819491646152 box36647_11_gram268_run0_eq (run_from_eq row36647Orientation.signs 8 5 0xa210a098908686a4a084a9649864a0526052504286a180619041 box36647_11_gram268_run8_eq (box36647_11_gram268_run16_eq))

def box36647_11_gram268 : Tree 11 := .close 21 0xa210a098908686a4a084a9649864a0526052504286a180619041a465a2654265a1652165819491646152
private theorem box36647_11_gram268_checked : box36647_11_gram268.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram267_left = true :=
  Tree.checkToFrom_close_eq box36647_11_gram268_run (by decide +kernel)

private def box36647_11_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram267_right.bind (run row36647Orientation.signs 8 0xa120a098a165a065a084a964805450428061904185a6a465a2654265216581949164))).map Grid.toRows)
private def box36647_11_gram269_run0 : Option (Grid 11) := box36647_11_gram269_run0Rows.map Grid.ofRows
private theorem box36647_11_gram269_run0_eq : (box36647_11_gram267_right.bind (run row36647Orientation.signs 8 0xa120a098a165a065a084a964805450428061904185a6a465a2654265216581949164)) = box36647_11_gram269_run0 := by decide +kernel

private def box36647_11_gram269_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram269_run0.bind (run row36647Orientation.signs 8 0xa120a098a165a065a084a964805450428061))).map Grid.toRows)
private def box36647_11_gram269_run8 : Option (Grid 11) := box36647_11_gram269_run8Rows.map Grid.ofRows
private theorem box36647_11_gram269_run8_eq : (box36647_11_gram269_run0.bind (run row36647Orientation.signs 8 0xa120a098a165a065a084a964805450428061)) = box36647_11_gram269_run8 := by decide +kernel

private def box36647_11_gram269_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram269_run8.bind (run row36647Orientation.signs 1 0xa120))).map Grid.toRows)
private def box36647_11_gram269_run16 : Option (Grid 11) := box36647_11_gram269_run16Rows.map Grid.ofRows
private theorem box36647_11_gram269_run16_eq : (box36647_11_gram269_run8.bind (run row36647Orientation.signs 1 0xa120)) = box36647_11_gram269_run16 := by decide +kernel

private theorem box36647_11_gram269_run : box36647_11_gram267_right.bind (run row36647Orientation.signs 17 0xa120a098a165a065a084a964805450428061904185a6a465a2654265216581949164) = box36647_11_gram269_run16 :=
  run_from_eq row36647Orientation.signs 8 9 0xa120a098a165a065a084a964805450428061904185a6a465a2654265216581949164 box36647_11_gram269_run0_eq (run_from_eq row36647Orientation.signs 8 1 0xa120a098a165a065a084a964805450428061 box36647_11_gram269_run8_eq (box36647_11_gram269_run16_eq))

def box36647_11_gram269 : Tree 11 := .close 17 0xa120a098a165a065a084a964805450428061904185a6a465a2654265216581949164
private theorem box36647_11_gram269_checked : box36647_11_gram269.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram267_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram269_run (by decide +kernel)

def box36647_11_gram267 : Tree 11 := .split 12 0x42109864406186a4615240525061a4654265216561949164 5 6 (136994537865100) box36647_11_gram268 box36647_11_gram269
private theorem box36647_11_gram267_checked : box36647_11_gram267.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram263_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram267_run box36647_11_gram267_left_eq box36647_11_gram267_right_eq box36647_11_gram268_checked box36647_11_gram269_checked

def box36647_11_gram263 : Tree 11 := .split 5 0x61526052425140515041 4 6 (-161947168607979) box36647_11_gram264 box36647_11_gram267
private theorem box36647_11_gram263_checked : box36647_11_gram263.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram262_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram263_run box36647_11_gram263_left_eq box36647_11_gram263_right_eq box36647_11_gram264_checked box36647_11_gram267_checked

private def box36647_11_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram262_right.bind (run row36647Orientation.signs 8 0x615421546152216586a461949154a465426586949864956464524251))).map Grid.toRows)
private def box36647_11_gram270_run0 : Option (Grid 11) := box36647_11_gram270_run0Rows.map Grid.ofRows
private theorem box36647_11_gram270_run0_eq : (box36647_11_gram262_right.bind (run row36647Orientation.signs 8 0x615421546152216586a461949154a465426586949864956464524251)) = box36647_11_gram270_run0 := by decide +kernel

private def box36647_11_gram270_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram270_run0.bind (run row36647Orientation.signs 6 0x615421546152216586a46194))).map Grid.toRows)
private def box36647_11_gram270_run8 : Option (Grid 11) := box36647_11_gram270_run8Rows.map Grid.ofRows
private theorem box36647_11_gram270_run8_eq : (box36647_11_gram270_run0.bind (run row36647Orientation.signs 6 0x615421546152216586a46194)) = box36647_11_gram270_run8 := by decide +kernel

private theorem box36647_11_gram270_run : box36647_11_gram262_right.bind (run row36647Orientation.signs 14 0x615421546152216586a461949154a465426586949864956464524251) = box36647_11_gram270_run8 :=
  run_from_eq row36647Orientation.signs 8 6 0x615421546152216586a461949154a465426586949864956464524251 box36647_11_gram270_run0_eq (box36647_11_gram270_run8_eq)

private def box36647_11_gram270_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram270_run8 0 0 5 6 (136994537865100) false).map Grid.toRows)
private def box36647_11_gram270_left : Option (Grid 11) := box36647_11_gram270_leftRows.map Grid.ofRows
private theorem box36647_11_gram270_left_eq : splitChild? row36647Orientation.signs box36647_11_gram270_run8 0 0 5 6 (136994537865100) false = box36647_11_gram270_left := by decide +kernel

private def box36647_11_gram270_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram270_run8 0 0 5 6 (136994537865100) true).map Grid.toRows)
private def box36647_11_gram270_right : Option (Grid 11) := box36647_11_gram270_rightRows.map Grid.ofRows
private theorem box36647_11_gram270_right_eq : splitChild? row36647Orientation.signs box36647_11_gram270_run8 0 0 5 6 (136994537865100) true = box36647_11_gram270_right := by decide +kernel

private def box36647_11_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram270_left.bind (run row36647Orientation.signs 8 0x84a2a482821082a681a68065605286a15061502185a6a2654265a165216581948564916461546152))).map Grid.toRows)
private def box36647_11_gram271_run0 : Option (Grid 11) := box36647_11_gram271_run0Rows.map Grid.ofRows
private theorem box36647_11_gram271_run0_eq : (box36647_11_gram270_left.bind (run row36647Orientation.signs 8 0x84a2a482821082a681a68065605286a15061502185a6a2654265a165216581948564916461546152)) = box36647_11_gram271_run0 := by decide +kernel

private def box36647_11_gram271_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram271_run0.bind (run row36647Orientation.signs 8 0x84a2a482821082a681a68065605286a15061502185a6a265))).map Grid.toRows)
private def box36647_11_gram271_run8 : Option (Grid 11) := box36647_11_gram271_run8Rows.map Grid.ofRows
private theorem box36647_11_gram271_run8_eq : (box36647_11_gram271_run0.bind (run row36647Orientation.signs 8 0x84a2a482821082a681a68065605286a15061502185a6a265)) = box36647_11_gram271_run8 := by decide +kernel

private def box36647_11_gram271_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram271_run8.bind (run row36647Orientation.signs 4 0x84a2a482821082a6))).map Grid.toRows)
private def box36647_11_gram271_run16 : Option (Grid 11) := box36647_11_gram271_run16Rows.map Grid.ofRows
private theorem box36647_11_gram271_run16_eq : (box36647_11_gram271_run8.bind (run row36647Orientation.signs 4 0x84a2a482821082a6)) = box36647_11_gram271_run16 := by decide +kernel

private theorem box36647_11_gram271_run : box36647_11_gram270_left.bind (run row36647Orientation.signs 20 0x84a2a482821082a681a68065605286a15061502185a6a2654265a165216581948564916461546152) = box36647_11_gram271_run16 :=
  run_from_eq row36647Orientation.signs 8 12 0x84a2a482821082a681a68065605286a15061502185a6a2654265a165216581948564916461546152 box36647_11_gram271_run0_eq (run_from_eq row36647Orientation.signs 8 4 0x84a2a482821082a681a68065605286a15061502185a6a265 box36647_11_gram271_run8_eq (box36647_11_gram271_run16_eq))

def box36647_11_gram271 : Tree 11 := .close 20 0x84a2a482821082a681a68065605286a15061502185a6a2654265a165216581948564916461546152
private theorem box36647_11_gram271_checked : box36647_11_gram271.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram270_left = true :=
  Tree.checkToFrom_close_eq box36647_11_gram271_run (by decide +kernel)

private def box36647_11_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram270_right.bind (run row36647Orientation.signs 8 0x84a2a482821082a982a68194a9649864916492546452615286a18061804181a6a465a2654265a1652165406586a486948194916461546452615260525061))).map Grid.toRows)
private def box36647_11_gram272_run0 : Option (Grid 11) := box36647_11_gram272_run0Rows.map Grid.ofRows
private theorem box36647_11_gram272_run0_eq : (box36647_11_gram270_right.bind (run row36647Orientation.signs 8 0x84a2a482821082a982a68194a9649864916492546452615286a18061804181a6a465a2654265a1652165406586a486948194916461546452615260525061)) = box36647_11_gram272_run0 := by decide +kernel

private def box36647_11_gram272_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram272_run0.bind (run row36647Orientation.signs 8 0x84a2a482821082a982a68194a9649864916492546452615286a18061804181a6a465a2654265a1652165406586a4))).map Grid.toRows)
private def box36647_11_gram272_run8 : Option (Grid 11) := box36647_11_gram272_run8Rows.map Grid.ofRows
private theorem box36647_11_gram272_run8_eq : (box36647_11_gram272_run0.bind (run row36647Orientation.signs 8 0x84a2a482821082a982a68194a9649864916492546452615286a18061804181a6a465a2654265a1652165406586a4)) = box36647_11_gram272_run8 := by decide +kernel

private def box36647_11_gram272_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram272_run8.bind (run row36647Orientation.signs 8 0x84a2a482821082a982a68194a9649864916492546452615286a180618041))).map Grid.toRows)
private def box36647_11_gram272_run16 : Option (Grid 11) := box36647_11_gram272_run16Rows.map Grid.ofRows
private theorem box36647_11_gram272_run16_eq : (box36647_11_gram272_run8.bind (run row36647Orientation.signs 8 0x84a2a482821082a982a68194a9649864916492546452615286a180618041)) = box36647_11_gram272_run16 := by decide +kernel

private def box36647_11_gram272_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram272_run16.bind (run row36647Orientation.signs 7 0x84a2a482821082a982a68194a964))).map Grid.toRows)
private def box36647_11_gram272_run24 : Option (Grid 11) := box36647_11_gram272_run24Rows.map Grid.ofRows
private theorem box36647_11_gram272_run24_eq : (box36647_11_gram272_run16.bind (run row36647Orientation.signs 7 0x84a2a482821082a982a68194a964)) = box36647_11_gram272_run24 := by decide +kernel

private theorem box36647_11_gram272_run : box36647_11_gram270_right.bind (run row36647Orientation.signs 31 0x84a2a482821082a982a68194a9649864916492546452615286a18061804181a6a465a2654265a1652165406586a486948194916461546452615260525061) = box36647_11_gram272_run24 :=
  run_from_eq row36647Orientation.signs 8 23 0x84a2a482821082a982a68194a9649864916492546452615286a18061804181a6a465a2654265a1652165406586a486948194916461546452615260525061 box36647_11_gram272_run0_eq (run_from_eq row36647Orientation.signs 8 15 0x84a2a482821082a982a68194a9649864916492546452615286a18061804181a6a465a2654265a1652165406586a4 box36647_11_gram272_run8_eq (run_from_eq row36647Orientation.signs 8 7 0x84a2a482821082a982a68194a9649864916492546452615286a180618041 box36647_11_gram272_run16_eq (box36647_11_gram272_run24_eq)))

def box36647_11_gram272 : Tree 11 := .close 31 0x84a2a482821082a982a68194a9649864916492546452615286a18061804181a6a465a2654265a1652165406586a486948194916461546452615260525061
private theorem box36647_11_gram272_checked : box36647_11_gram272.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram270_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram272_run (by decide +kernel)

def box36647_11_gram270 : Tree 11 := .split 14 0x615421546152216586a461949154a465426586949864956464524251 5 6 (136994537865100) box36647_11_gram271 box36647_11_gram272
private theorem box36647_11_gram270_checked : box36647_11_gram270.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram262_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram270_run box36647_11_gram270_left_eq box36647_11_gram270_right_eq box36647_11_gram271_checked box36647_11_gram272_checked

def box36647_11_gram262 : Tree 11 := .split 5 0x43a821a6a465a2654265 4 5 (12231384150709) box36647_11_gram263 box36647_11_gram270
private theorem box36647_11_gram262_checked : box36647_11_gram262.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram248_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram262_run box36647_11_gram262_left_eq box36647_11_gram262_right_eq box36647_11_gram263_checked box36647_11_gram270_checked

def box36647_11_gram248 : Tree 11 := .split 5 0x21a66194915442a69564 5 6 (124518222493661) box36647_11_gram249 box36647_11_gram262
theorem box36647_11_gram248_checked : box36647_11_gram248.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram228_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram248_run box36647_11_gram248_left_eq box36647_11_gram248_right_eq box36647_11_gram249_checked box36647_11_gram262_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
