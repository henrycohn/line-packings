module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box31.Bounds

/-! # Gram checks for row 27686 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_31_gram1706_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1705_left.bind (run row27686Orientation.signs 4 0x6372327092747031))).map Grid.toRows)
private def box27686_31_gram1706_run0 : Option (Grid 12) := box27686_31_gram1706_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1706_run0_eq : (box27686_31_gram1705_left.bind (run row27686Orientation.signs 4 0x6372327092747031)) = box27686_31_gram1706_run0 := by decide +kernel

private theorem box27686_31_gram1706_run : box27686_31_gram1705_left.bind (run row27686Orientation.signs 4 0x6372327092747031) = box27686_31_gram1706_run0 :=
  box27686_31_gram1706_run0_eq

private def box27686_31_gram1706_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1706_run0 0 0 1 10 (41630651223080) false).map Grid.toRows)
private def box27686_31_gram1706_left : Option (Grid 12) := box27686_31_gram1706_leftRows.map Grid.ofRows
private theorem box27686_31_gram1706_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1706_run0 0 0 1 10 (41630651223080) false = box27686_31_gram1706_left := by decide +kernel

private def box27686_31_gram1706_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1706_run0 0 0 1 10 (41630651223080) true).map Grid.toRows)
private def box27686_31_gram1706_right : Option (Grid 12) := box27686_31_gram1706_rightRows.map Grid.ofRows
private theorem box27686_31_gram1706_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1706_run0 0 0 1 10 (41630651223080) true = box27686_31_gram1706_right := by decide +kernel

private def box27686_31_gram1707_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1706_left.bind (run row27686Orientation.signs 21 0x98404081849040818490984097838173807387a184a1a451983084a78173807387a175a154a1a471a451))).map Grid.toRows)
private def box27686_31_gram1707_run0 : Option (Grid 12) := box27686_31_gram1707_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1707_run0_eq : (box27686_31_gram1706_left.bind (run row27686Orientation.signs 21 0x98404081849040818490984097838173807387a184a1a451983084a78173807387a175a154a1a471a451)) = box27686_31_gram1707_run0 := by decide +kernel

private theorem box27686_31_gram1707_run : box27686_31_gram1706_left.bind (run row27686Orientation.signs 21 0x98404081849040818490984097838173807387a184a1a451983084a78173807387a175a154a1a471a451) = box27686_31_gram1707_run0 :=
  box27686_31_gram1707_run0_eq

private def box27686_31_gram1707_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1707_run0 0 0 1 7 (-41300402572187) false).map Grid.toRows)
private def box27686_31_gram1707_left : Option (Grid 12) := box27686_31_gram1707_leftRows.map Grid.ofRows
private theorem box27686_31_gram1707_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1707_run0 0 0 1 7 (-41300402572187) false = box27686_31_gram1707_left := by decide +kernel

private def box27686_31_gram1707_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1707_run0 0 0 1 7 (-41300402572187) true).map Grid.toRows)
private def box27686_31_gram1707_right : Option (Grid 12) := box27686_31_gram1707_rightRows.map Grid.ofRows
private theorem box27686_31_gram1707_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1707_run0 0 0 1 7 (-41300402572187) true = box27686_31_gram1707_right := by decide +kernel

private def box27686_31_gram1708_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1707_left.bind (run row27686Orientation.signs 18 0xa198917481939783817387a18791a9719871a941974171949174978391839173817387a1))).map Grid.toRows)
private def box27686_31_gram1708_run0 : Option (Grid 12) := box27686_31_gram1708_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1708_run0_eq : (box27686_31_gram1707_left.bind (run row27686Orientation.signs 18 0xa198917481939783817387a18791a9719871a941974171949174978391839173817387a1)) = box27686_31_gram1708_run0 := by decide +kernel

private theorem box27686_31_gram1708_run : box27686_31_gram1707_left.bind (run row27686Orientation.signs 18 0xa198917481939783817387a18791a9719871a941974171949174978391839173817387a1) = box27686_31_gram1708_run0 :=
  box27686_31_gram1708_run0_eq

def box27686_31_gram1708 : Tree 12 := .close 18 0xa198917481939783817387a18791a9719871a941974171949174978391839173817387a1
private theorem box27686_31_gram1708_checked : box27686_31_gram1708.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1707_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1708_run (by decide +kernel)

private def box27686_31_gram1709_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1707_right.bind (run row27686Orientation.signs 32 0x638760877632b781408184909840638764a5b184957497838073a653763287a184a140815371a45175418490637063876375b183527381738073765387a184a1867063703270b3a86087b7839573817380737653607287a175a154a1a471a3715371437175417031))).map Grid.toRows)
private def box27686_31_gram1709_run0 : Option (Grid 12) := box27686_31_gram1709_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1709_run0_eq : (box27686_31_gram1707_right.bind (run row27686Orientation.signs 32 0x638760877632b781408184909840638764a5b184957497838073a653763287a184a140815371a45175418490637063876375b183527381738073765387a184a1867063703270b3a86087b7839573817380737653607287a175a154a1a471a3715371437175417031)) = box27686_31_gram1709_run0 := by decide +kernel

private def box27686_31_gram1709_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1709_run0.bind (run row27686Orientation.signs 20 0x638760877632b781408184909840638764a5b184957497838073a653763287a184a140815371a451))).map Grid.toRows)
private def box27686_31_gram1709_run32 : Option (Grid 12) := box27686_31_gram1709_run32Rows.map Grid.ofRows
private theorem box27686_31_gram1709_run32_eq : (box27686_31_gram1709_run0.bind (run row27686Orientation.signs 20 0x638760877632b781408184909840638764a5b184957497838073a653763287a184a140815371a451)) = box27686_31_gram1709_run32 := by decide +kernel

private theorem box27686_31_gram1709_run : box27686_31_gram1707_right.bind (run row27686Orientation.signs 52 0x638760877632b781408184909840638764a5b184957497838073a653763287a184a140815371a45175418490637063876375b183527381738073765387a184a1867063703270b3a86087b7839573817380737653607287a175a154a1a471a3715371437175417031) = box27686_31_gram1709_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x638760877632b781408184909840638764a5b184957497838073a653763287a184a140815371a45175418490637063876375b183527381738073765387a184a1867063703270b3a86087b7839573817380737653607287a175a154a1a471a3715371437175417031 box27686_31_gram1709_run0_eq (box27686_31_gram1709_run32_eq)

private def box27686_31_gram1709_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1709_run32 0 0 3 7 (74960377582070) false).map Grid.toRows)
private def box27686_31_gram1709_left : Option (Grid 12) := box27686_31_gram1709_leftRows.map Grid.ofRows
private theorem box27686_31_gram1709_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1709_run32 0 0 3 7 (74960377582070) false = box27686_31_gram1709_left := by decide +kernel

private def box27686_31_gram1709_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1709_run32 0 0 3 7 (74960377582070) true).map Grid.toRows)
private def box27686_31_gram1709_right : Option (Grid 12) := box27686_31_gram1709_rightRows.map Grid.ofRows
private theorem box27686_31_gram1709_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1709_run32 0 0 3 7 (74960377582070) true = box27686_31_gram1709_right := by decide +kernel

private def box27686_31_gram1710_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1709_left.bind (run row27686Orientation.signs 32 0xb98098409830843080b990b8b09898b6807396538072b06287a184a140815321849021809840864096b86387608782b664a5b2859574978386739573857382735273817321738073a653763287a184a1408185418490637032709840b2976387b58685939783857381738073925360727632a3715371703132708640))).map Grid.toRows)
private def box27686_31_gram1710_run0 : Option (Grid 12) := box27686_31_gram1710_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1710_run0_eq : (box27686_31_gram1709_left.bind (run row27686Orientation.signs 32 0xb98098409830843080b990b8b09898b6807396538072b06287a184a140815321849021809840864096b86387608782b664a5b2859574978386739573857382735273817321738073a653763287a184a1408185418490637032709840b2976387b58685939783857381738073925360727632a3715371703132708640)) = box27686_31_gram1710_run0 := by decide +kernel

private def box27686_31_gram1710_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1710_run0.bind (run row27686Orientation.signs 30 0xb98098409830843080b990b8b09898b6807396538072b06287a184a140815321849021809840864096b86387608782b664a5b2859574978386739573))).map Grid.toRows)
private def box27686_31_gram1710_run32 : Option (Grid 12) := box27686_31_gram1710_run32Rows.map Grid.ofRows
private theorem box27686_31_gram1710_run32_eq : (box27686_31_gram1710_run0.bind (run row27686Orientation.signs 30 0xb98098409830843080b990b8b09898b6807396538072b06287a184a140815321849021809840864096b86387608782b664a5b2859574978386739573)) = box27686_31_gram1710_run32 := by decide +kernel

private theorem box27686_31_gram1710_run : box27686_31_gram1709_left.bind (run row27686Orientation.signs 62 0xb98098409830843080b990b8b09898b6807396538072b06287a184a140815321849021809840864096b86387608782b664a5b2859574978386739573857382735273817321738073a653763287a184a1408185418490637032709840b2976387b58685939783857381738073925360727632a3715371703132708640) = box27686_31_gram1710_run32 :=
  run_from_eq row27686Orientation.signs 32 30 0xb98098409830843080b990b8b09898b6807396538072b06287a184a140815321849021809840864096b86387608782b664a5b2859574978386739573857382735273817321738073a653763287a184a1408185418490637032709840b2976387b58685939783857381738073925360727632a3715371703132708640 box27686_31_gram1710_run0_eq (box27686_31_gram1710_run32_eq)

def box27686_31_gram1710 : Tree 12 := .close 62 0xb98098409830843080b990b8b09898b6807396538072b06287a184a140815321849021809840864096b86387608782b664a5b2859574978386739573857382735273817321738073a653763287a184a1408185418490637032709840b2976387b58685939783857381738073925360727632a3715371703132708640
private theorem box27686_31_gram1710_checked : box27686_31_gram1710.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1709_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1710_run (by decide +kernel)

private def box27686_31_gram1711_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1709_right.bind (run row27686Orientation.signs 31 0xb490b480b098b06298406087b285827352738073b253763287a184a1408185418490637032706387b5868593867395738573817376536072537170316370))).map Grid.toRows)
private def box27686_31_gram1711_run0 : Option (Grid 12) := box27686_31_gram1711_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1711_run0_eq : (box27686_31_gram1709_right.bind (run row27686Orientation.signs 31 0xb490b480b098b06298406087b285827352738073b253763287a184a1408185418490637032706387b5868593867395738573817376536072537170316370)) = box27686_31_gram1711_run0 := by decide +kernel

private theorem box27686_31_gram1711_run : box27686_31_gram1709_right.bind (run row27686Orientation.signs 31 0xb490b480b098b06298406087b285827352738073b253763287a184a1408185418490637032706387b5868593867395738573817376536072537170316370) = box27686_31_gram1711_run0 :=
  box27686_31_gram1711_run0_eq

def box27686_31_gram1711 : Tree 12 := .close 31 0xb490b480b098b06298406087b285827352738073b253763287a184a1408185418490637032706387b5868593867395738573817376536072537170316370
private theorem box27686_31_gram1711_checked : box27686_31_gram1711.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1709_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1711_run (by decide +kernel)

def box27686_31_gram1709 : Tree 12 := .split 52 0x638760877632b781408184909840638764a5b184957497838073a653763287a184a140815371a45175418490637063876375b183527381738073765387a184a1867063703270b3a86087b7839573817380737653607287a175a154a1a471a3715371437175417031 3 7 (74960377582070) box27686_31_gram1710 box27686_31_gram1711
private theorem box27686_31_gram1709_checked : box27686_31_gram1709.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1707_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1709_run box27686_31_gram1709_left_eq box27686_31_gram1709_right_eq box27686_31_gram1710_checked box27686_31_gram1711_checked

def box27686_31_gram1707 : Tree 12 := .split 21 0x98404081849040818490984097838173807387a184a1a451983084a78173807387a175a154a1a471a451 1 7 (-41300402572187) box27686_31_gram1708 box27686_31_gram1709
private theorem box27686_31_gram1707_checked : box27686_31_gram1707.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1706_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1707_run box27686_31_gram1707_left_eq box27686_31_gram1707_right_eq box27686_31_gram1708_checked box27686_31_gram1709_checked

private def box27686_31_gram1712_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1706_right.bind (run row27686Orientation.signs 5 0x817397839830807375a1))).map Grid.toRows)
private def box27686_31_gram1712_run0 : Option (Grid 12) := box27686_31_gram1712_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1712_run0_eq : (box27686_31_gram1706_right.bind (run row27686Orientation.signs 5 0x817397839830807375a1)) = box27686_31_gram1712_run0 := by decide +kernel

private theorem box27686_31_gram1712_run : box27686_31_gram1706_right.bind (run row27686Orientation.signs 5 0x817397839830807375a1) = box27686_31_gram1712_run0 :=
  box27686_31_gram1712_run0_eq

private def box27686_31_gram1712_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1712_run0 0 0 1 7 (-41300402572187) false).map Grid.toRows)
private def box27686_31_gram1712_left : Option (Grid 12) := box27686_31_gram1712_leftRows.map Grid.ofRows
private theorem box27686_31_gram1712_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1712_run0 0 0 1 7 (-41300402572187) false = box27686_31_gram1712_left := by decide +kernel

private def box27686_31_gram1712_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1712_run0 0 0 1 7 (-41300402572187) true).map Grid.toRows)
private def box27686_31_gram1712_right : Option (Grid 12) := box27686_31_gram1712_rightRows.map Grid.ofRows
private theorem box27686_31_gram1712_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1712_run0 0 0 1 7 (-41300402572187) true = box27686_31_gram1712_right := by decide +kernel

private def box27686_31_gram1713_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1712_left.bind (run row27686Orientation.signs 15 0x987197417194917497839183817387a18193817387a19871973191749173))).map Grid.toRows)
private def box27686_31_gram1713_run0 : Option (Grid 12) := box27686_31_gram1713_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1713_run0_eq : (box27686_31_gram1712_left.bind (run row27686Orientation.signs 15 0x987197417194917497839183817387a18193817387a19871973191749173)) = box27686_31_gram1713_run0 := by decide +kernel

private theorem box27686_31_gram1713_run : box27686_31_gram1712_left.bind (run row27686Orientation.signs 15 0x987197417194917497839183817387a18193817387a19871973191749173) = box27686_31_gram1713_run0 :=
  box27686_31_gram1713_run0_eq

def box27686_31_gram1713 : Tree 12 := .close 15 0x987197417194917497839183817387a18193817387a19871973191749173
private theorem box27686_31_gram1713_checked : box27686_31_gram1713.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1712_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1713_run (by decide +kernel)

private def box27686_31_gram1714_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1712_right.bind (run row27686Orientation.signs 19 0x87a140817653637284a15471847563758573847381737653607287a175a18571a47154717031))).map Grid.toRows)
private def box27686_31_gram1714_run0 : Option (Grid 12) := box27686_31_gram1714_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1714_run0_eq : (box27686_31_gram1712_right.bind (run row27686Orientation.signs 19 0x87a140817653637284a15471847563758573847381737653607287a175a18571a47154717031)) = box27686_31_gram1714_run0 := by decide +kernel

private theorem box27686_31_gram1714_run : box27686_31_gram1712_right.bind (run row27686Orientation.signs 19 0x87a140817653637284a15471847563758573847381737653607287a175a18571a47154717031) = box27686_31_gram1714_run0 :=
  box27686_31_gram1714_run0_eq

private def box27686_31_gram1714_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1714_run0 0 0 3 7 (74960377582070) false).map Grid.toRows)
private def box27686_31_gram1714_left : Option (Grid 12) := box27686_31_gram1714_leftRows.map Grid.ofRows
private theorem box27686_31_gram1714_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1714_run0 0 0 3 7 (74960377582070) false = box27686_31_gram1714_left := by decide +kernel

private def box27686_31_gram1714_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1714_run0 0 0 3 7 (74960377582070) true).map Grid.toRows)
private def box27686_31_gram1714_right : Option (Grid 12) := box27686_31_gram1714_rightRows.map Grid.ofRows
private theorem box27686_31_gram1714_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1714_run0 0 0 3 7 (74960377582070) true = box27686_31_gram1714_right := by decide +kernel

private def box27686_31_gram1715_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1714_left.bind (run row27686Orientation.signs 32 0x91749783918398b0b062b0986087b2857632b0a86387b586b276ba85763285a1b781a0819840864063876087b58664a5b184b18386738573827381738073a653763287a184a1408184906370984063876087917381738073763287a184a140818490637032708640b3a8608764a5b79452738173a0738073a65376536072a3715371703163703270))).map Grid.toRows)
private def box27686_31_gram1715_run0 : Option (Grid 12) := box27686_31_gram1715_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1715_run0_eq : (box27686_31_gram1714_left.bind (run row27686Orientation.signs 32 0x91749783918398b0b062b0986087b2857632b0a86387b586b276ba85763285a1b781a0819840864063876087b58664a5b184b18386738573827381738073a653763287a184a1408184906370984063876087917381738073763287a184a140818490637032708640b3a8608764a5b79452738173a0738073a65376536072a3715371703163703270)) = box27686_31_gram1715_run0 := by decide +kernel

private def box27686_31_gram1715_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1715_run0.bind (run row27686Orientation.signs 32 0x91749783918398b0b062b0986087b2857632b0a86387b586b276ba85763285a1b781a0819840864063876087b58664a5b184b18386738573827381738073a653763287a184a14081))).map Grid.toRows)
private def box27686_31_gram1715_run32 : Option (Grid 12) := box27686_31_gram1715_run32Rows.map Grid.ofRows
private theorem box27686_31_gram1715_run32_eq : (box27686_31_gram1715_run0.bind (run row27686Orientation.signs 32 0x91749783918398b0b062b0986087b2857632b0a86387b586b276ba85763285a1b781a0819840864063876087b58664a5b184b18386738573827381738073a653763287a184a14081)) = box27686_31_gram1715_run32 := by decide +kernel

private def box27686_31_gram1715_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1715_run32.bind (run row27686Orientation.signs 4 0x91749783918398b0))).map Grid.toRows)
private def box27686_31_gram1715_run64 : Option (Grid 12) := box27686_31_gram1715_run64Rows.map Grid.ofRows
private theorem box27686_31_gram1715_run64_eq : (box27686_31_gram1715_run32.bind (run row27686Orientation.signs 4 0x91749783918398b0)) = box27686_31_gram1715_run64 := by decide +kernel

private theorem box27686_31_gram1715_run : box27686_31_gram1714_left.bind (run row27686Orientation.signs 68 0x91749783918398b0b062b0986087b2857632b0a86387b586b276ba85763285a1b781a0819840864063876087b58664a5b184b18386738573827381738073a653763287a184a1408184906370984063876087917381738073763287a184a140818490637032708640b3a8608764a5b79452738173a0738073a65376536072a3715371703163703270) = box27686_31_gram1715_run64 :=
  run_from_eq row27686Orientation.signs 32 36 0x91749783918398b0b062b0986087b2857632b0a86387b586b276ba85763285a1b781a0819840864063876087b58664a5b184b18386738573827381738073a653763287a184a1408184906370984063876087917381738073763287a184a140818490637032708640b3a8608764a5b79452738173a0738073a65376536072a3715371703163703270 box27686_31_gram1715_run0_eq (run_from_eq row27686Orientation.signs 32 4 0x91749783918398b0b062b0986087b2857632b0a86387b586b276ba85763285a1b781a0819840864063876087b58664a5b184b18386738573827381738073a653763287a184a14081 box27686_31_gram1715_run32_eq (box27686_31_gram1715_run64_eq))

def box27686_31_gram1715 : Tree 12 := .close 68 0x91749783918398b0b062b0986087b2857632b0a86387b586b276ba85763285a1b781a0819840864063876087b58664a5b184b18386738573827381738073a653763287a184a1408184906370984063876087917381738073763287a184a140818490637032708640b3a8608764a5b79452738173a0738073a65376536072a3715371703163703270
private theorem box27686_31_gram1715_checked : box27686_31_gram1715.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1714_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1715_run (by decide +kernel)

private def box27686_31_gram1716_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1714_right.bind (run row27686Orientation.signs 32 0x917497839183917398b0b098b06298406087b2858073763287a14081849098406387b586b276b78586738273763284a14081b0a86387b586ba85867385738173763287a185a16387b586857381738073763287a185a184a1a081637086406387608764a58573527381738073a653763287a14081a67184906370327086409830608764a56375b7838173a0738073a65376536072a371537170316370))).map Grid.toRows)
private def box27686_31_gram1716_run0 : Option (Grid 12) := box27686_31_gram1716_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1716_run0_eq : (box27686_31_gram1714_right.bind (run row27686Orientation.signs 32 0x917497839183917398b0b098b06298406087b2858073763287a14081849098406387b586b276b78586738273763284a14081b0a86387b586ba85867385738173763287a185a16387b586857381738073763287a185a184a1a081637086406387608764a58573527381738073a653763287a14081a67184906370327086409830608764a56375b7838173a0738073a65376536072a371537170316370)) = box27686_31_gram1716_run0 := by decide +kernel

private def box27686_31_gram1716_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1716_run0.bind (run row27686Orientation.signs 32 0x917497839183917398b0b098b06298406087b2858073763287a14081849098406387b586b276b78586738273763284a14081b0a86387b586ba85867385738173763287a185a16387b586857381738073763287a185a184a1a0816370))).map Grid.toRows)
private def box27686_31_gram1716_run32 : Option (Grid 12) := box27686_31_gram1716_run32Rows.map Grid.ofRows
private theorem box27686_31_gram1716_run32_eq : (box27686_31_gram1716_run0.bind (run row27686Orientation.signs 32 0x917497839183917398b0b098b06298406087b2858073763287a14081849098406387b586b276b78586738273763284a14081b0a86387b586ba85867385738173763287a185a16387b586857381738073763287a185a184a1a0816370)) = box27686_31_gram1716_run32 := by decide +kernel

private def box27686_31_gram1716_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1716_run32.bind (run row27686Orientation.signs 14 0x917497839183917398b0b098b06298406087b2858073763287a14081))).map Grid.toRows)
private def box27686_31_gram1716_run64 : Option (Grid 12) := box27686_31_gram1716_run64Rows.map Grid.ofRows
private theorem box27686_31_gram1716_run64_eq : (box27686_31_gram1716_run32.bind (run row27686Orientation.signs 14 0x917497839183917398b0b098b06298406087b2858073763287a14081)) = box27686_31_gram1716_run64 := by decide +kernel

private theorem box27686_31_gram1716_run : box27686_31_gram1714_right.bind (run row27686Orientation.signs 78 0x917497839183917398b0b098b06298406087b2858073763287a14081849098406387b586b276b78586738273763284a14081b0a86387b586ba85867385738173763287a185a16387b586857381738073763287a185a184a1a081637086406387608764a58573527381738073a653763287a14081a67184906370327086409830608764a56375b7838173a0738073a65376536072a371537170316370) = box27686_31_gram1716_run64 :=
  run_from_eq row27686Orientation.signs 32 46 0x917497839183917398b0b098b06298406087b2858073763287a14081849098406387b586b276b78586738273763284a14081b0a86387b586ba85867385738173763287a185a16387b586857381738073763287a185a184a1a081637086406387608764a58573527381738073a653763287a14081a67184906370327086409830608764a56375b7838173a0738073a65376536072a371537170316370 box27686_31_gram1716_run0_eq (run_from_eq row27686Orientation.signs 32 14 0x917497839183917398b0b098b06298406087b2858073763287a14081849098406387b586b276b78586738273763284a14081b0a86387b586ba85867385738173763287a185a16387b586857381738073763287a185a184a1a0816370 box27686_31_gram1716_run32_eq (box27686_31_gram1716_run64_eq))

def box27686_31_gram1716 : Tree 12 := .close 78 0x917497839183917398b0b098b06298406087b2858073763287a14081849098406387b586b276b78586738273763284a14081b0a86387b586ba85867385738173763287a185a16387b586857381738073763287a185a184a1a081637086406387608764a58573527381738073a653763287a14081a67184906370327086409830608764a56375b7838173a0738073a65376536072a371537170316370
private theorem box27686_31_gram1716_checked : box27686_31_gram1716.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1714_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1716_run (by decide +kernel)

def box27686_31_gram1714 : Tree 12 := .split 19 0x87a140817653637284a15471847563758573847381737653607287a175a18571a47154717031 3 7 (74960377582070) box27686_31_gram1715 box27686_31_gram1716
private theorem box27686_31_gram1714_checked : box27686_31_gram1714.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1712_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1714_run box27686_31_gram1714_left_eq box27686_31_gram1714_right_eq box27686_31_gram1715_checked box27686_31_gram1716_checked

def box27686_31_gram1712 : Tree 12 := .split 5 0x817397839830807375a1 1 7 (-41300402572187) box27686_31_gram1713 box27686_31_gram1714
private theorem box27686_31_gram1712_checked : box27686_31_gram1712.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1706_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1712_run box27686_31_gram1712_left_eq box27686_31_gram1712_right_eq box27686_31_gram1713_checked box27686_31_gram1714_checked

def box27686_31_gram1706 : Tree 12 := .split 4 0x6372327092747031 1 10 (41630651223080) box27686_31_gram1707 box27686_31_gram1712
theorem box27686_31_gram1706_checked : box27686_31_gram1706.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1705_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1706_run box27686_31_gram1706_left_eq box27686_31_gram1706_right_eq box27686_31_gram1707_checked box27686_31_gram1712_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
