module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box19.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box19.Bounds

/-! # Gram checks for row 27686 on coherence interval 19

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_19_gram1408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1258_right.bind (run row27686Orientation.signs 8 0x70a29541a031703171a354a1a471a351))).map Grid.toRows)
private def box27686_19_gram1408_run0 : Option (Grid 12) := box27686_19_gram1408_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1408_run0_eq : (box27686_19_gram1258_right.bind (run row27686Orientation.signs 8 0x70a29541a031703171a354a1a471a351)) = box27686_19_gram1408_run0 := by decide +kernel

private theorem box27686_19_gram1408_run : box27686_19_gram1258_right.bind (run row27686Orientation.signs 8 0x70a29541a031703171a354a1a471a351) = box27686_19_gram1408_run0 :=
  box27686_19_gram1408_run0_eq

private def box27686_19_gram1408_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1408_run0 0 0 3 7 (41569988459791) false).map Grid.toRows)
private def box27686_19_gram1408_left : Option (Grid 12) := box27686_19_gram1408_leftRows.map Grid.ofRows
private theorem box27686_19_gram1408_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1408_run0 0 0 3 7 (41569988459791) false = box27686_19_gram1408_left := by decide +kernel

private def box27686_19_gram1408_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1408_run0 0 0 3 7 (41569988459791) true).map Grid.toRows)
private def box27686_19_gram1408_right : Option (Grid 12) := box27686_19_gram1408_rightRows.map Grid.ofRows
private theorem box27686_19_gram1408_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1408_run0 0 0 3 7 (41569988459791) true = box27686_19_gram1408_right := by decide +kernel

private def box27686_19_gram1409_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1408_left.bind (run row27686Orientation.signs 32 0x63b9b3756375617521a3b7819671b19321739741762132a0a94098409140b7a8b375617521a390a380a3ba81b78197a375a3b193b573a27321739143a0724031762132a0a940914043a781a7b37587a173a1b781a4718471a3715371437121a390a3b193a273a1732173807391437031403132a0a940914084a743a781a7b37576a2a07287a173a1b781a03170314031a62161a5a67587a375a371a321a390a3b193a273a1732173a6539143635287a173a1a3715371437132a0a940914043a781a7b375b79497a387a375a371a390a3b783a2735273a1736372a07287a173a1a471a3715371a0317031403132a0a940b3a843a781a787a375a371a3a273a173a07287a173a1a471a37153714371a0317031403132a043a775a381a371a3a273a173a073a37170313270))).map Grid.toRows)
private def box27686_19_gram1409_run0 : Option (Grid 12) := box27686_19_gram1409_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1409_run0_eq : (box27686_19_gram1408_left.bind (run row27686Orientation.signs 32 0x63b9b3756375617521a3b7819671b19321739741762132a0a94098409140b7a8b375617521a390a380a3ba81b78197a375a3b193b573a27321739143a0724031762132a0a940914043a781a7b37587a173a1b781a4718471a3715371437121a390a3b193a273a1732173807391437031403132a0a940914084a743a781a7b37576a2a07287a173a1b781a03170314031a62161a5a67587a375a371a321a390a3b193a273a1732173a6539143635287a173a1a3715371437132a0a940914043a781a7b375b79497a387a375a371a390a3b783a2735273a1736372a07287a173a1a471a3715371a0317031403132a0a940b3a843a781a787a375a371a3a273a173a07287a173a1a471a37153714371a0317031403132a043a775a381a371a3a273a173a073a37170313270)) = box27686_19_gram1409_run0 := by decide +kernel

private def box27686_19_gram1409_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1409_run0.bind (run row27686Orientation.signs 32 0x63b9b3756375617521a3b7819671b19321739741762132a0a94098409140b7a8b375617521a390a380a3ba81b78197a375a3b193b573a27321739143a0724031762132a0a940914043a781a7b37587a173a1b781a4718471a3715371437121a390a3b193a273a1732173807391437031403132a0a940914084a743a781a7b37576a2a07287a173a1b781a03170314031a62161a5a67587a375a371a321a390a3b193a273a1732173a6539143635287a173a1a3715371437132a0a940914043a781a7b375b79497a387a375a371a390a3b783a2735273a1736372a07287a173a1a471a3715371a0317031))).map Grid.toRows)
private def box27686_19_gram1409_run32 : Option (Grid 12) := box27686_19_gram1409_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1409_run32_eq : (box27686_19_gram1409_run0.bind (run row27686Orientation.signs 32 0x63b9b3756375617521a3b7819671b19321739741762132a0a94098409140b7a8b375617521a390a380a3ba81b78197a375a3b193b573a27321739143a0724031762132a0a940914043a781a7b37587a173a1b781a4718471a3715371437121a390a3b193a273a1732173807391437031403132a0a940914084a743a781a7b37576a2a07287a173a1b781a03170314031a62161a5a67587a375a371a321a390a3b193a273a1732173a6539143635287a173a1a3715371437132a0a940914043a781a7b375b79497a387a375a371a390a3b783a2735273a1736372a07287a173a1a471a3715371a0317031)) = box27686_19_gram1409_run32 := by decide +kernel

private def box27686_19_gram1409_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1409_run32.bind (run row27686Orientation.signs 32 0x63b9b3756375617521a3b7819671b19321739741762132a0a94098409140b7a8b375617521a390a380a3ba81b78197a375a3b193b573a27321739143a0724031762132a0a940914043a781a7b37587a173a1b781a4718471a3715371437121a390a3b193a273a1732173807391437031403132a0a940914084a743a781a7b37576a2a07287a173a1b781a03170314031a62161a5a67587a375a371a321a390a3b193a273a1732173a653))).map Grid.toRows)
private def box27686_19_gram1409_run64 : Option (Grid 12) := box27686_19_gram1409_run64Rows.map Grid.ofRows
private theorem box27686_19_gram1409_run64_eq : (box27686_19_gram1409_run32.bind (run row27686Orientation.signs 32 0x63b9b3756375617521a3b7819671b19321739741762132a0a94098409140b7a8b375617521a390a380a3ba81b78197a375a3b193b573a27321739143a0724031762132a0a940914043a781a7b37587a173a1b781a4718471a3715371437121a390a3b193a273a1732173807391437031403132a0a940914084a743a781a7b37576a2a07287a173a1b781a03170314031a62161a5a67587a375a371a321a390a3b193a273a1732173a653)) = box27686_19_gram1409_run64 := by decide +kernel

private def box27686_19_gram1409_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1409_run64.bind (run row27686Orientation.signs 32 0x63b9b3756375617521a3b7819671b19321739741762132a0a94098409140b7a8b375617521a390a380a3ba81b78197a375a3b193b573a27321739143a0724031762132a0a940914043a781a7b37587a173a1b781a4718471a3715371437121a390a3b193a273a1732173))).map Grid.toRows)
private def box27686_19_gram1409_run96 : Option (Grid 12) := box27686_19_gram1409_run96Rows.map Grid.ofRows
private theorem box27686_19_gram1409_run96_eq : (box27686_19_gram1409_run64.bind (run row27686Orientation.signs 32 0x63b9b3756375617521a3b7819671b19321739741762132a0a94098409140b7a8b375617521a390a380a3ba81b78197a375a3b193b573a27321739143a0724031762132a0a940914043a781a7b37587a173a1b781a4718471a3715371437121a390a3b193a273a1732173)) = box27686_19_gram1409_run96 := by decide +kernel

private def box27686_19_gram1409_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1409_run96.bind (run row27686Orientation.signs 21 0x63b9b3756375617521a3b7819671b19321739741762132a0a94098409140b7a8b375617521a390a380a3))).map Grid.toRows)
private def box27686_19_gram1409_run128 : Option (Grid 12) := box27686_19_gram1409_run128Rows.map Grid.ofRows
private theorem box27686_19_gram1409_run128_eq : (box27686_19_gram1409_run96.bind (run row27686Orientation.signs 21 0x63b9b3756375617521a3b7819671b19321739741762132a0a94098409140b7a8b375617521a390a380a3)) = box27686_19_gram1409_run128 := by decide +kernel

private theorem box27686_19_gram1409_run : box27686_19_gram1408_left.bind (run row27686Orientation.signs 149 0x63b9b3756375617521a3b7819671b19321739741762132a0a94098409140b7a8b375617521a390a380a3ba81b78197a375a3b193b573a27321739143a0724031762132a0a940914043a781a7b37587a173a1b781a4718471a3715371437121a390a3b193a273a1732173807391437031403132a0a940914084a743a781a7b37576a2a07287a173a1b781a03170314031a62161a5a67587a375a371a321a390a3b193a273a1732173a6539143635287a173a1a3715371437132a0a940914043a781a7b375b79497a387a375a371a390a3b783a2735273a1736372a07287a173a1a471a3715371a0317031403132a0a940b3a843a781a787a375a371a3a273a173a07287a173a1a471a37153714371a0317031403132a043a775a381a371a3a273a173a073a37170313270) = box27686_19_gram1409_run128 :=
  run_from_eq row27686Orientation.signs 32 117 0x63b9b3756375617521a3b7819671b19321739741762132a0a94098409140b7a8b375617521a390a380a3ba81b78197a375a3b193b573a27321739143a0724031762132a0a940914043a781a7b37587a173a1b781a4718471a3715371437121a390a3b193a273a1732173807391437031403132a0a940914084a743a781a7b37576a2a07287a173a1b781a03170314031a62161a5a67587a375a371a321a390a3b193a273a1732173a6539143635287a173a1a3715371437132a0a940914043a781a7b375b79497a387a375a371a390a3b783a2735273a1736372a07287a173a1a471a3715371a0317031403132a0a940b3a843a781a787a375a371a3a273a173a07287a173a1a471a37153714371a0317031403132a043a775a381a371a3a273a173a073a37170313270 box27686_19_gram1409_run0_eq (run_from_eq row27686Orientation.signs 32 85 0x63b9b3756375617521a3b7819671b19321739741762132a0a94098409140b7a8b375617521a390a380a3ba81b78197a375a3b193b573a27321739143a0724031762132a0a940914043a781a7b37587a173a1b781a4718471a3715371437121a390a3b193a273a1732173807391437031403132a0a940914084a743a781a7b37576a2a07287a173a1b781a03170314031a62161a5a67587a375a371a321a390a3b193a273a1732173a6539143635287a173a1a3715371437132a0a940914043a781a7b375b79497a387a375a371a390a3b783a2735273a1736372a07287a173a1a471a3715371a0317031 box27686_19_gram1409_run32_eq (run_from_eq row27686Orientation.signs 32 53 0x63b9b3756375617521a3b7819671b19321739741762132a0a94098409140b7a8b375617521a390a380a3ba81b78197a375a3b193b573a27321739143a0724031762132a0a940914043a781a7b37587a173a1b781a4718471a3715371437121a390a3b193a273a1732173807391437031403132a0a940914084a743a781a7b37576a2a07287a173a1b781a03170314031a62161a5a67587a375a371a321a390a3b193a273a1732173a653 box27686_19_gram1409_run64_eq (run_from_eq row27686Orientation.signs 32 21 0x63b9b3756375617521a3b7819671b19321739741762132a0a94098409140b7a8b375617521a390a380a3ba81b78197a375a3b193b573a27321739143a0724031762132a0a940914043a781a7b37587a173a1b781a4718471a3715371437121a390a3b193a273a1732173 box27686_19_gram1409_run96_eq (box27686_19_gram1409_run128_eq))))

private def box27686_19_gram1409_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1409_run128 0 0 3 7 (31088839654879) false).map Grid.toRows)
private def box27686_19_gram1409_left : Option (Grid 12) := box27686_19_gram1409_leftRows.map Grid.ofRows
private theorem box27686_19_gram1409_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1409_run128 0 0 3 7 (31088839654879) false = box27686_19_gram1409_left := by decide +kernel

private def box27686_19_gram1409_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1409_run128 0 0 3 7 (31088839654879) true).map Grid.toRows)
private def box27686_19_gram1409_right : Option (Grid 12) := box27686_19_gram1409_rightRows.map Grid.ofRows
private theorem box27686_19_gram1409_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1409_run128 0 0 3 7 (31088839654879) true = box27686_19_gram1409_right := by decide +kernel

private def box27686_19_gram1410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1409_left.bind (run row27686Orientation.signs 32 0x765475a3649396838673765364537632643286b164715471537143714231762186b963b943a781a7b3756375b1756175b18487a396a375a371a321a3b193a673b573a653a37153717621))).map Grid.toRows)
private def box27686_19_gram1410_run0 : Option (Grid 12) := box27686_19_gram1410_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1410_run0_eq : (box27686_19_gram1409_left.bind (run row27686Orientation.signs 32 0x765475a3649396838673765364537632643286b164715471537143714231762186b963b943a781a7b3756375b1756175b18487a396a375a371a321a3b193a673b573a653a37153717621)) = box27686_19_gram1410_run0 := by decide +kernel

private def box27686_19_gram1410_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1410_run0.bind (run row27686Orientation.signs 5 0x765475a3649396838673))).map Grid.toRows)
private def box27686_19_gram1410_run32 : Option (Grid 12) := box27686_19_gram1410_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1410_run32_eq : (box27686_19_gram1410_run0.bind (run row27686Orientation.signs 5 0x765475a3649396838673)) = box27686_19_gram1410_run32 := by decide +kernel

private theorem box27686_19_gram1410_run : box27686_19_gram1409_left.bind (run row27686Orientation.signs 37 0x765475a3649396838673765364537632643286b164715471537143714231762186b963b943a781a7b3756375b1756175b18487a396a375a371a321a3b193a673b573a653a37153717621) = box27686_19_gram1410_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x765475a3649396838673765364537632643286b164715471537143714231762186b963b943a781a7b3756375b1756175b18487a396a375a371a321a3b193a673b573a653a37153717621 box27686_19_gram1410_run0_eq (box27686_19_gram1410_run32_eq)

def box27686_19_gram1410 : Tree 12 := .close 37 0x765475a3649396838673765364537632643286b164715471537143714231762186b963b943a781a7b3756375b1756175b18487a396a375a371a321a3b193a673b573a653a37153717621
private theorem box27686_19_gram1410_checked : box27686_19_gram1410.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1409_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1410_run (by decide +kernel)

private def box27686_19_gram1411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1409_right.bind (run row27686Orientation.signs 32 0x9761974196317631914063b996b898b661a5b375637596a375a390a3a673a173a65391437632b781a37143714031862132a0a940984086b963b943a781a7b3756375617587a375a371a321a390a3b193a273827321738073a0729671a371537197317031))).map Grid.toRows)
private def box27686_19_gram1411_run0 : Option (Grid 12) := box27686_19_gram1411_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1411_run0_eq : (box27686_19_gram1409_right.bind (run row27686Orientation.signs 32 0x9761974196317631914063b996b898b661a5b375637596a375a390a3a673a173a65391437632b781a37143714031862132a0a940984086b963b943a781a7b3756375617587a375a371a321a390a3b193a273827321738073a0729671a371537197317031)) = box27686_19_gram1411_run0 := by decide +kernel

private def box27686_19_gram1411_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1411_run0.bind (run row27686Orientation.signs 18 0x9761974196317631914063b996b898b661a5b375637596a375a390a3a673a173a6539143))).map Grid.toRows)
private def box27686_19_gram1411_run32 : Option (Grid 12) := box27686_19_gram1411_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1411_run32_eq : (box27686_19_gram1411_run0.bind (run row27686Orientation.signs 18 0x9761974196317631914063b996b898b661a5b375637596a375a390a3a673a173a6539143)) = box27686_19_gram1411_run32 := by decide +kernel

private theorem box27686_19_gram1411_run : box27686_19_gram1409_right.bind (run row27686Orientation.signs 50 0x9761974196317631914063b996b898b661a5b375637596a375a390a3a673a173a65391437632b781a37143714031862132a0a940984086b963b943a781a7b3756375617587a375a371a321a390a3b193a273827321738073a0729671a371537197317031) = box27686_19_gram1411_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x9761974196317631914063b996b898b661a5b375637596a375a390a3a673a173a65391437632b781a37143714031862132a0a940984086b963b943a781a7b3756375617587a375a371a321a390a3b193a273827321738073a0729671a371537197317031 box27686_19_gram1411_run0_eq (box27686_19_gram1411_run32_eq)

def box27686_19_gram1411 : Tree 12 := .close 50 0x9761974196317631914063b996b898b661a5b375637596a375a390a3a673a173a65391437632b781a37143714031862132a0a940984086b963b943a781a7b3756375617587a375a371a321a390a3b193a273827321738073a0729671a371537197317031
private theorem box27686_19_gram1411_checked : box27686_19_gram1411.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1409_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1411_run (by decide +kernel)

def box27686_19_gram1409 : Tree 12 := .split 149 0x63b9b3756375617521a3b7819671b19321739741762132a0a94098409140b7a8b375617521a390a380a3ba81b78197a375a3b193b573a27321739143a0724031762132a0a940914043a781a7b37587a173a1b781a4718471a3715371437121a390a3b193a273a1732173807391437031403132a0a940914084a743a781a7b37576a2a07287a173a1b781a03170314031a62161a5a67587a375a371a321a390a3b193a273a1732173a6539143635287a173a1a3715371437132a0a940914043a781a7b375b79497a387a375a371a390a3b783a2735273a1736372a07287a173a1a471a3715371a0317031403132a0a940b3a843a781a787a375a371a3a273a173a07287a173a1a471a37153714371a0317031403132a043a775a381a371a3a273a173a073a37170313270 3 7 (31088839654879) box27686_19_gram1410 box27686_19_gram1411
private theorem box27686_19_gram1409_checked : box27686_19_gram1409.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1408_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1409_run box27686_19_gram1409_left_eq box27686_19_gram1409_right_eq box27686_19_gram1410_checked box27686_19_gram1411_checked

private def box27686_19_gram1412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1408_right.bind (run row27686Orientation.signs 5 0x327070a2a273a17575a3))).map Grid.toRows)
private def box27686_19_gram1412_run0 : Option (Grid 12) := box27686_19_gram1412_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1412_run0_eq : (box27686_19_gram1408_right.bind (run row27686Orientation.signs 5 0x327070a2a273a17575a3)) = box27686_19_gram1412_run0 := by decide +kernel

private theorem box27686_19_gram1412_run : box27686_19_gram1408_right.bind (run row27686Orientation.signs 5 0x327070a2a273a17575a3) = box27686_19_gram1412_run0 :=
  box27686_19_gram1412_run0_eq

private def box27686_19_gram1412_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1412_run0 0 0 1 7 (-50353849165510) false).map Grid.toRows)
private def box27686_19_gram1412_left : Option (Grid 12) := box27686_19_gram1412_leftRows.map Grid.ofRows
private theorem box27686_19_gram1412_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1412_run0 0 0 1 7 (-50353849165510) false = box27686_19_gram1412_left := by decide +kernel

private def box27686_19_gram1412_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1412_run0 0 0 1 7 (-50353849165510) true).map Grid.toRows)
private def box27686_19_gram1412_right : Option (Grid 12) := box27686_19_gram1412_rightRows.map Grid.ofRows
private theorem box27686_19_gram1412_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1412_run0 0 0 1 7 (-50353849165510) true = box27686_19_gram1412_right := by decide +kernel

private theorem box27686_19_gram1413_run : box27686_19_gram1412_left.bind (run row27686Orientation.signs 0 0x0) = box27686_19_gram1412_left :=
  run_from_zero row27686Orientation.signs 0 box27686_19_gram1412_left

private def box27686_19_gram1413_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1412_left 0 0 1 10 (175530547164509) false).map Grid.toRows)
private def box27686_19_gram1413_left : Option (Grid 12) := box27686_19_gram1413_leftRows.map Grid.ofRows
private theorem box27686_19_gram1413_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1412_left 0 0 1 10 (175530547164509) false = box27686_19_gram1413_left := by decide +kernel

private def box27686_19_gram1413_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1412_left 0 0 1 10 (175530547164509) true).map Grid.toRows)
private def box27686_19_gram1413_right : Option (Grid 12) := box27686_19_gram1413_rightRows.map Grid.ofRows
private theorem box27686_19_gram1413_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1412_left 0 0 1 10 (175530547164509) true = box27686_19_gram1413_right := by decide +kernel

private def box27686_19_gram1414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1413_left.bind (run row27686Orientation.signs 3 0x43a787a175a1))).map Grid.toRows)
private def box27686_19_gram1414_run0 : Option (Grid 12) := box27686_19_gram1414_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1414_run0_eq : (box27686_19_gram1413_left.bind (run row27686Orientation.signs 3 0x43a787a175a1)) = box27686_19_gram1414_run0 := by decide +kernel

private theorem box27686_19_gram1414_run : box27686_19_gram1413_left.bind (run row27686Orientation.signs 3 0x43a787a175a1) = box27686_19_gram1414_run0 :=
  box27686_19_gram1414_run0_eq

private def box27686_19_gram1414_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1414_run0 0 0 3 7 (53159378559899) false).map Grid.toRows)
private def box27686_19_gram1414_left : Option (Grid 12) := box27686_19_gram1414_leftRows.map Grid.ofRows
private theorem box27686_19_gram1414_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1414_run0 0 0 3 7 (53159378559899) false = box27686_19_gram1414_left := by decide +kernel

private def box27686_19_gram1414_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1414_run0 0 0 3 7 (53159378559899) true).map Grid.toRows)
private def box27686_19_gram1414_right : Option (Grid 12) := box27686_19_gram1414_rightRows.map Grid.ofRows
private theorem box27686_19_gram1414_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1414_run0 0 0 3 7 (53159378559899) true = box27686_19_gram1414_right := by decide +kernel

private def box27686_19_gram1415_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1414_left.bind (run row27686Orientation.signs 32 0x61a5a62161a521a3a62132a0a9409840914021a761a521a3a273827332a0a27332a0a65376a2635280a3a27352739143637280a1847154715371a031403132a084a743a7a67587a375a381a3a273a072a371537143717031))).map Grid.toRows)
private def box27686_19_gram1415_run0 : Option (Grid 12) := box27686_19_gram1415_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1415_run0_eq : (box27686_19_gram1414_left.bind (run row27686Orientation.signs 32 0x61a5a62161a521a3a62132a0a9409840914021a761a521a3a273827332a0a27332a0a65376a2635280a3a27352739143637280a1847154715371a031403132a084a743a7a67587a375a381a3a273a072a371537143717031)) = box27686_19_gram1415_run0 := by decide +kernel

private def box27686_19_gram1415_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1415_run0.bind (run row27686Orientation.signs 12 0x61a5a62161a521a3a62132a0a9409840914021a761a521a3))).map Grid.toRows)
private def box27686_19_gram1415_run32 : Option (Grid 12) := box27686_19_gram1415_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1415_run32_eq : (box27686_19_gram1415_run0.bind (run row27686Orientation.signs 12 0x61a5a62161a521a3a62132a0a9409840914021a761a521a3)) = box27686_19_gram1415_run32 := by decide +kernel

private theorem box27686_19_gram1415_run : box27686_19_gram1414_left.bind (run row27686Orientation.signs 44 0x61a5a62161a521a3a62132a0a9409840914021a761a521a3a273827332a0a27332a0a65376a2635280a3a27352739143637280a1847154715371a031403132a084a743a7a67587a375a381a3a273a072a371537143717031) = box27686_19_gram1415_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x61a5a62161a521a3a62132a0a9409840914021a761a521a3a273827332a0a27332a0a65376a2635280a3a27352739143637280a1847154715371a031403132a084a743a7a67587a375a381a3a273a072a371537143717031 box27686_19_gram1415_run0_eq (box27686_19_gram1415_run32_eq)

private def box27686_19_gram1415_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1415_run32 0 0 1 7 (-60060200016524) false).map Grid.toRows)
private def box27686_19_gram1415_left : Option (Grid 12) := box27686_19_gram1415_leftRows.map Grid.ofRows
private theorem box27686_19_gram1415_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1415_run32 0 0 1 7 (-60060200016524) false = box27686_19_gram1415_left := by decide +kernel

private def box27686_19_gram1415_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1415_run32 0 0 1 7 (-60060200016524) true).map Grid.toRows)
private def box27686_19_gram1415_right : Option (Grid 12) := box27686_19_gram1415_rightRows.map Grid.ofRows
private theorem box27686_19_gram1415_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1415_run32 0 0 1 7 (-60060200016524) true = box27686_19_gram1415_right := by decide +kernel

private def box27686_19_gram1416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1415_left.bind (run row27686Orientation.signs 32 0x7691768196719761762186b996b821a798b6617597a375a3a27321739143967153718621762132a0a94098409740914043a721a7617575a381a390a3a27321739143a072a4718471a371537143719741973170317621))).map Grid.toRows)
private def box27686_19_gram1416_run0 : Option (Grid 12) := box27686_19_gram1416_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1416_run0_eq : (box27686_19_gram1415_left.bind (run row27686Orientation.signs 32 0x7691768196719761762186b996b821a798b6617597a375a3a27321739143967153718621762132a0a94098409740914043a721a7617575a381a390a3a27321739143a072a4718471a371537143719741973170317621)) = box27686_19_gram1416_run0 := by decide +kernel

private def box27686_19_gram1416_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1416_run0.bind (run row27686Orientation.signs 11 0x7691768196719761762186b996b821a798b6617597a3))).map Grid.toRows)
private def box27686_19_gram1416_run32 : Option (Grid 12) := box27686_19_gram1416_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1416_run32_eq : (box27686_19_gram1416_run0.bind (run row27686Orientation.signs 11 0x7691768196719761762186b996b821a798b6617597a3)) = box27686_19_gram1416_run32 := by decide +kernel

private theorem box27686_19_gram1416_run : box27686_19_gram1415_left.bind (run row27686Orientation.signs 43 0x7691768196719761762186b996b821a798b6617597a375a3a27321739143967153718621762132a0a94098409740914043a721a7617575a381a390a3a27321739143a072a4718471a371537143719741973170317621) = box27686_19_gram1416_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x7691768196719761762186b996b821a798b6617597a375a3a27321739143967153718621762132a0a94098409740914043a721a7617575a381a390a3a27321739143a072a4718471a371537143719741973170317621 box27686_19_gram1416_run0_eq (box27686_19_gram1416_run32_eq)

def box27686_19_gram1416 : Tree 12 := .close 43 0x7691768196719761762186b996b821a798b6617597a375a3a27321739143967153718621762132a0a94098409740914043a721a7617575a381a390a3a27321739143a072a4718471a371537143719741973170317621
private theorem box27686_19_gram1416_checked : box27686_19_gram1416.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1415_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1416_run (by decide +kernel)

private def box27686_19_gram1417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1415_right.bind (run row27686Orientation.signs 32 0x98609640642086b960a996b842a798b690a380a380a1967164719731a0314031a62186217621602142a0a94098409140821086b981a721a796756475617587a375a321a390a3a2738073975395439143a07287a196719571a47184715471a371537143716451973170317621))).map Grid.toRows)
private def box27686_19_gram1417_run0 : Option (Grid 12) := box27686_19_gram1417_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1417_run0_eq : (box27686_19_gram1415_right.bind (run row27686Orientation.signs 32 0x98609640642086b960a996b842a798b690a380a380a1967164719731a0314031a62186217621602142a0a94098409140821086b981a721a796756475617587a375a321a390a3a2738073975395439143a07287a196719571a47184715471a371537143716451973170317621)) = box27686_19_gram1417_run0 := by decide +kernel

private def box27686_19_gram1417_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1417_run0.bind (run row27686Orientation.signs 22 0x98609640642086b960a996b842a798b690a380a380a1967164719731a0314031a62186217621602142a0a940))).map Grid.toRows)
private def box27686_19_gram1417_run32 : Option (Grid 12) := box27686_19_gram1417_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1417_run32_eq : (box27686_19_gram1417_run0.bind (run row27686Orientation.signs 22 0x98609640642086b960a996b842a798b690a380a380a1967164719731a0314031a62186217621602142a0a940)) = box27686_19_gram1417_run32 := by decide +kernel

private theorem box27686_19_gram1417_run : box27686_19_gram1415_right.bind (run row27686Orientation.signs 54 0x98609640642086b960a996b842a798b690a380a380a1967164719731a0314031a62186217621602142a0a94098409140821086b981a721a796756475617587a375a321a390a3a2738073975395439143a07287a196719571a47184715471a371537143716451973170317621) = box27686_19_gram1417_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x98609640642086b960a996b842a798b690a380a380a1967164719731a0314031a62186217621602142a0a94098409140821086b981a721a796756475617587a375a321a390a3a2738073975395439143a07287a196719571a47184715471a371537143716451973170317621 box27686_19_gram1417_run0_eq (box27686_19_gram1417_run32_eq)

def box27686_19_gram1417 : Tree 12 := .close 54 0x98609640642086b960a996b842a798b690a380a380a1967164719731a0314031a62186217621602142a0a94098409140821086b981a721a796756475617587a375a321a390a3a2738073975395439143a07287a196719571a47184715471a371537143716451973170317621
private theorem box27686_19_gram1417_checked : box27686_19_gram1417.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1415_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1417_run (by decide +kernel)

def box27686_19_gram1415 : Tree 12 := .split 44 0x61a5a62161a521a3a62132a0a9409840914021a761a521a3a273827332a0a27332a0a65376a2635280a3a27352739143637280a1847154715371a031403132a084a743a7a67587a375a381a3a273a072a371537143717031 1 7 (-60060200016524) box27686_19_gram1416 box27686_19_gram1417
private theorem box27686_19_gram1415_checked : box27686_19_gram1415.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1414_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1415_run box27686_19_gram1415_left_eq box27686_19_gram1415_right_eq box27686_19_gram1416_checked box27686_19_gram1417_checked

private def box27686_19_gram1418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1414_right.bind (run row27686Orientation.signs 18 0x32a0a273527376a232a0a27332a0a273637280a1403132a0a273a072a371537143717031))).map Grid.toRows)
private def box27686_19_gram1418_run0 : Option (Grid 12) := box27686_19_gram1418_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1418_run0_eq : (box27686_19_gram1414_right.bind (run row27686Orientation.signs 18 0x32a0a273527376a232a0a27332a0a273637280a1403132a0a273a072a371537143717031)) = box27686_19_gram1418_run0 := by decide +kernel

private theorem box27686_19_gram1418_run : box27686_19_gram1414_right.bind (run row27686Orientation.signs 18 0x32a0a273527376a232a0a27332a0a273637280a1403132a0a273a072a371537143717031) = box27686_19_gram1418_run0 :=
  box27686_19_gram1418_run0_eq

private def box27686_19_gram1418_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1418_run0 0 0 1 7 (-60060200016524) false).map Grid.toRows)
private def box27686_19_gram1418_left : Option (Grid 12) := box27686_19_gram1418_leftRows.map Grid.ofRows
private theorem box27686_19_gram1418_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1418_run0 0 0 1 7 (-60060200016524) false = box27686_19_gram1418_left := by decide +kernel

private def box27686_19_gram1418_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1418_run0 0 0 1 7 (-60060200016524) true).map Grid.toRows)
private def box27686_19_gram1418_right : Option (Grid 12) := box27686_19_gram1418_rightRows.map Grid.ofRows
private theorem box27686_19_gram1418_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1418_run0 0 0 1 7 (-60060200016524) true = box27686_19_gram1418_right := by decide +kernel

private def box27686_19_gram1419_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1418_left.bind (run row27686Orientation.signs 32 0x96b898b69671862176219840974091402130321086b921a79675617597a390a380a3a2738273914380a1967195718471a051973150314031762132a0a94098402130321084a743a732a721a761a5a67587a381a380a3a2732173a0735073a65391439043a072635275a1a471a371537143717031))).map Grid.toRows)
private def box27686_19_gram1419_run0 : Option (Grid 12) := box27686_19_gram1419_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1419_run0_eq : (box27686_19_gram1418_left.bind (run row27686Orientation.signs 32 0x96b898b69671862176219840974091402130321086b921a79675617597a390a380a3a2738273914380a1967195718471a051973150314031762132a0a94098402130321084a743a732a721a761a5a67587a381a380a3a2732173a0735073a65391439043a072635275a1a471a371537143717031)) = box27686_19_gram1419_run0 := by decide +kernel

private def box27686_19_gram1419_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1419_run0.bind (run row27686Orientation.signs 26 0x96b898b69671862176219840974091402130321086b921a79675617597a390a380a3a2738273914380a1967195718471a0519731))).map Grid.toRows)
private def box27686_19_gram1419_run32 : Option (Grid 12) := box27686_19_gram1419_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1419_run32_eq : (box27686_19_gram1419_run0.bind (run row27686Orientation.signs 26 0x96b898b69671862176219840974091402130321086b921a79675617597a390a380a3a2738273914380a1967195718471a0519731)) = box27686_19_gram1419_run32 := by decide +kernel

private theorem box27686_19_gram1419_run : box27686_19_gram1418_left.bind (run row27686Orientation.signs 58 0x96b898b69671862176219840974091402130321086b921a79675617597a390a380a3a2738273914380a1967195718471a051973150314031762132a0a94098402130321084a743a732a721a761a5a67587a381a380a3a2732173a0735073a65391439043a072635275a1a471a371537143717031) = box27686_19_gram1419_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x96b898b69671862176219840974091402130321086b921a79675617597a390a380a3a2738273914380a1967195718471a051973150314031762132a0a94098402130321084a743a732a721a761a5a67587a381a380a3a2732173a0735073a65391439043a072635275a1a471a371537143717031 box27686_19_gram1419_run0_eq (box27686_19_gram1419_run32_eq)

def box27686_19_gram1419 : Tree 12 := .close 58 0x96b898b69671862176219840974091402130321086b921a79675617597a390a380a3a2738273914380a1967195718471a051973150314031762132a0a94098402130321084a743a732a721a761a5a67587a381a380a3a2732173a0735073a65391439043a072635275a1a471a371537143717031
private theorem box27686_19_gram1419_checked : box27686_19_gram1419.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1418_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1419_run (by decide +kernel)

private def box27686_19_gram1420_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1418_right.bind (run row27686Orientation.signs 5 0x312032a721a7a273a371))).map Grid.toRows)
private def box27686_19_gram1420_run0 : Option (Grid 12) := box27686_19_gram1420_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1420_run0_eq : (box27686_19_gram1418_right.bind (run row27686Orientation.signs 5 0x312032a721a7a273a371)) = box27686_19_gram1420_run0 := by decide +kernel

private theorem box27686_19_gram1420_run : box27686_19_gram1418_right.bind (run row27686Orientation.signs 5 0x312032a721a7a273a371) = box27686_19_gram1420_run0 :=
  box27686_19_gram1420_run0_eq

def box27686_19_gram1420 : Tree 12 := .close 5 0x312032a721a7a273a371
private theorem box27686_19_gram1420_checked : box27686_19_gram1420.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1418_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1420_run (by decide +kernel)

def box27686_19_gram1418 : Tree 12 := .split 18 0x32a0a273527376a232a0a27332a0a273637280a1403132a0a273a072a371537143717031 1 7 (-60060200016524) box27686_19_gram1419 box27686_19_gram1420
private theorem box27686_19_gram1418_checked : box27686_19_gram1418.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1414_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1418_run box27686_19_gram1418_left_eq box27686_19_gram1418_right_eq box27686_19_gram1419_checked box27686_19_gram1420_checked

def box27686_19_gram1414 : Tree 12 := .split 3 0x43a787a175a1 3 7 (53159378559899) box27686_19_gram1415 box27686_19_gram1418
private theorem box27686_19_gram1414_checked : box27686_19_gram1414.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1413_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1414_run box27686_19_gram1414_left_eq box27686_19_gram1414_right_eq box27686_19_gram1415_checked box27686_19_gram1418_checked

private def box27686_19_gram1421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1413_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_19_gram1421_run0 : Option (Grid 12) := box27686_19_gram1421_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1421_run0_eq : (box27686_19_gram1413_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_19_gram1421_run0 := by decide +kernel

private theorem box27686_19_gram1421_run : box27686_19_gram1413_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_19_gram1421_run0 :=
  box27686_19_gram1421_run0_eq

def box27686_19_gram1421 : Tree 12 := .close 1 0xa031
private theorem box27686_19_gram1421_checked : box27686_19_gram1421.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1413_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1421_run (by decide +kernel)

def box27686_19_gram1413 : Tree 12 := .split 0 0x0 1 10 (175530547164509) box27686_19_gram1414 box27686_19_gram1421
private theorem box27686_19_gram1413_checked : box27686_19_gram1413.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1412_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1413_run box27686_19_gram1413_left_eq box27686_19_gram1413_right_eq box27686_19_gram1414_checked box27686_19_gram1421_checked

private def box27686_19_gram1422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1412_right.bind (run row27686Orientation.signs 19 0xa372a231a3212130321032a721a721a3a27373a1a37132a0a17571a3a273a07273a1a3717031))).map Grid.toRows)
private def box27686_19_gram1422_run0 : Option (Grid 12) := box27686_19_gram1422_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1422_run0_eq : (box27686_19_gram1412_right.bind (run row27686Orientation.signs 19 0xa372a231a3212130321032a721a721a3a27373a1a37132a0a17571a3a273a07273a1a3717031)) = box27686_19_gram1422_run0 := by decide +kernel

private theorem box27686_19_gram1422_run : box27686_19_gram1412_right.bind (run row27686Orientation.signs 19 0xa372a231a3212130321032a721a721a3a27373a1a37132a0a17571a3a273a07273a1a3717031) = box27686_19_gram1422_run0 :=
  box27686_19_gram1422_run0_eq

def box27686_19_gram1422 : Tree 12 := .close 19 0xa372a231a3212130321032a721a721a3a27373a1a37132a0a17571a3a273a07273a1a3717031
private theorem box27686_19_gram1422_checked : box27686_19_gram1422.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1412_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1422_run (by decide +kernel)

def box27686_19_gram1412 : Tree 12 := .split 5 0x327070a2a273a17575a3 1 7 (-50353849165510) box27686_19_gram1413 box27686_19_gram1422
private theorem box27686_19_gram1412_checked : box27686_19_gram1412.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1408_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1412_run box27686_19_gram1412_left_eq box27686_19_gram1412_right_eq box27686_19_gram1413_checked box27686_19_gram1422_checked

def box27686_19_gram1408 : Tree 12 := .split 8 0x70a29541a031703171a354a1a471a351 3 7 (41569988459791) box27686_19_gram1409 box27686_19_gram1412
theorem box27686_19_gram1408_checked : box27686_19_gram1408.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1258_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1408_run box27686_19_gram1408_left_eq box27686_19_gram1408_right_eq box27686_19_gram1409_checked box27686_19_gram1412_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
