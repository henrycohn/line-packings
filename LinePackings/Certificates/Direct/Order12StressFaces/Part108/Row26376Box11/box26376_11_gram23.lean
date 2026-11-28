module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26376Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26376Box11.Bounds

/-! # Gram checks for row 26376 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box26376_11_gram23_run : box26376_11_gram22_left.bind (run row26376Orientation.signs 0 0x0) = box26376_11_gram22_left :=
  run_from_zero row26376Orientation.signs 0 box26376_11_gram22_left

private def box26376_11_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_11_gram22_left 0 0 3 11 (-45144642465331) false).map Grid.toRows)
private def box26376_11_gram23_left : Option (Grid 12) := box26376_11_gram23_leftRows.map Grid.ofRows
private theorem box26376_11_gram23_left_eq : splitChild? row26376Orientation.signs box26376_11_gram22_left 0 0 3 11 (-45144642465331) false = box26376_11_gram23_left := by decide +kernel

private def box26376_11_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_11_gram22_left 0 0 3 11 (-45144642465331) true).map Grid.toRows)
private def box26376_11_gram23_right : Option (Grid 12) := box26376_11_gram23_rightRows.map Grid.ofRows
private theorem box26376_11_gram23_right_eq : splitChild? row26376Orientation.signs box26376_11_gram22_left 0 0 3 11 (-45144642465331) true = box26376_11_gram23_right := by decide +kernel

private theorem box26376_11_gram24_run : box26376_11_gram23_left.bind (run row26376Orientation.signs 0 0x0) = box26376_11_gram23_left :=
  run_from_zero row26376Orientation.signs 0 box26376_11_gram23_left

private def box26376_11_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_11_gram23_left 0 0 1 11 (99487009378140) false).map Grid.toRows)
private def box26376_11_gram24_left : Option (Grid 12) := box26376_11_gram24_leftRows.map Grid.ofRows
private theorem box26376_11_gram24_left_eq : splitChild? row26376Orientation.signs box26376_11_gram23_left 0 0 1 11 (99487009378140) false = box26376_11_gram24_left := by decide +kernel

private def box26376_11_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_11_gram23_left 0 0 1 11 (99487009378140) true).map Grid.toRows)
private def box26376_11_gram24_right : Option (Grid 12) := box26376_11_gram24_rightRows.map Grid.ofRows
private theorem box26376_11_gram24_right_eq : splitChild? row26376Orientation.signs box26376_11_gram23_left 0 0 1 11 (99487009378140) true = box26376_11_gram24_right := by decide +kernel

private def box26376_11_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_11_gram24_left.bind (run row26376Orientation.signs 24 0x98b185b1984085baa3b8ba5398538543804386b1ba81a39563b490b484b391b381b3b953a9b154b153b1ba81b431b031))).map Grid.toRows)
private def box26376_11_gram25_run0 : Option (Grid 12) := box26376_11_gram25_run0Rows.map Grid.ofRows
private theorem box26376_11_gram25_run0_eq : (box26376_11_gram24_left.bind (run row26376Orientation.signs 24 0x98b185b1984085baa3b8ba5398538543804386b1ba81a39563b490b484b391b381b3b953a9b154b153b1ba81b431b031)) = box26376_11_gram25_run0 := by decide +kernel

private theorem box26376_11_gram25_run : box26376_11_gram24_left.bind (run row26376Orientation.signs 24 0x98b185b1984085baa3b8ba5398538543804386b1ba81a39563b490b484b391b381b3b953a9b154b153b1ba81b431b031) = box26376_11_gram25_run0 :=
  box26376_11_gram25_run0_eq

private def box26376_11_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_11_gram25_run0 0 0 3 11 (-54968978495448) false).map Grid.toRows)
private def box26376_11_gram25_left : Option (Grid 12) := box26376_11_gram25_leftRows.map Grid.ofRows
private theorem box26376_11_gram25_left_eq : splitChild? row26376Orientation.signs box26376_11_gram25_run0 0 0 3 11 (-54968978495448) false = box26376_11_gram25_left := by decide +kernel

private def box26376_11_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_11_gram25_run0 0 0 3 11 (-54968978495448) true).map Grid.toRows)
private def box26376_11_gram25_right : Option (Grid 12) := box26376_11_gram25_rightRows.map Grid.ofRows
private theorem box26376_11_gram25_right_eq : splitChild? row26376Orientation.signs box26376_11_gram25_run0 0 0 3 11 (-54968978495448) true = box26376_11_gram25_right := by decide +kernel

private def box26376_11_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_11_gram25_left.bind (run row26376Orientation.signs 32 0x8097709498b3706287a176a187b974b971b9b7a9a1b5b9a5b7a591a571a561946094a9b3a6b396b3ba83ba539043804375a9a9b8a6b8a3b893b8b798a1b5b9a598a5a395a98563b4a9b398b385b384b381b3ba83ba5353b1b431))).map Grid.toRows)
private def box26376_11_gram26_run0 : Option (Grid 12) := box26376_11_gram26_run0Rows.map Grid.ofRows
private theorem box26376_11_gram26_run0_eq : (box26376_11_gram25_left.bind (run row26376Orientation.signs 32 0x8097709498b3706287a176a187b974b971b9b7a9a1b5b9a5b7a591a571a561946094a9b3a6b396b3ba83ba539043804375a9a9b8a6b8a3b893b8b798a1b5b9a598a5a395a98563b4a9b398b385b384b381b3ba83ba5353b1b431)) = box26376_11_gram26_run0 := by decide +kernel

private def box26376_11_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_11_gram26_run0.bind (run row26376Orientation.signs 13 0x8097709498b3706287a176a187b974b971b9b7a9a1b5b9a5b7a5))).map Grid.toRows)
private def box26376_11_gram26_run32 : Option (Grid 12) := box26376_11_gram26_run32Rows.map Grid.ofRows
private theorem box26376_11_gram26_run32_eq : (box26376_11_gram26_run0.bind (run row26376Orientation.signs 13 0x8097709498b3706287a176a187b974b971b9b7a9a1b5b9a5b7a5)) = box26376_11_gram26_run32 := by decide +kernel

private theorem box26376_11_gram26_run : box26376_11_gram25_left.bind (run row26376Orientation.signs 45 0x8097709498b3706287a176a187b974b971b9b7a9a1b5b9a5b7a591a571a561946094a9b3a6b396b3ba83ba539043804375a9a9b8a6b8a3b893b8b798a1b5b9a598a5a395a98563b4a9b398b385b384b381b3ba83ba5353b1b431) = box26376_11_gram26_run32 :=
  run_from_eq row26376Orientation.signs 32 13 0x8097709498b3706287a176a187b974b971b9b7a9a1b5b9a5b7a591a571a561946094a9b3a6b396b3ba83ba539043804375a9a9b8a6b8a3b893b8b798a1b5b9a598a5a395a98563b4a9b398b385b384b381b3ba83ba5353b1b431 box26376_11_gram26_run0_eq (box26376_11_gram26_run32_eq)

def box26376_11_gram26 : Tree 12 := .close 45 0x8097709498b3706287a176a187b974b971b9b7a9a1b5b9a5b7a591a571a561946094a9b3a6b396b3ba83ba539043804375a9a9b8a6b8a3b893b8b798a1b5b9a598a5a395a98563b4a9b398b385b384b381b3ba83ba5353b1b431
private theorem box26376_11_gram26_checked : box26376_11_gram26.checkToFrom row26376Orientation.signs (fun _ => false) box26376_11_gram25_left = true :=
  Tree.checkToFrom_close_eq box26376_11_gram26_run (by decide +kernel)

private def box26376_11_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_11_gram25_right.bind (run row26376Orientation.signs 32 0x8261862182902130321032b992a7a297619496b386b38043a2b192b1ba81b261826121b0b210a9b8a1b598a563b490b4619498b396b385b384b381b3b95353b1b431b031))).map Grid.toRows)
private def box26376_11_gram27_run0 : Option (Grid 12) := box26376_11_gram27_run0Rows.map Grid.ofRows
private theorem box26376_11_gram27_run0_eq : (box26376_11_gram25_right.bind (run row26376Orientation.signs 32 0x8261862182902130321032b992a7a297619496b386b38043a2b192b1ba81b261826121b0b210a9b8a1b598a563b490b4619498b396b385b384b381b3b95353b1b431b031)) = box26376_11_gram27_run0 := by decide +kernel

private def box26376_11_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_11_gram27_run0.bind (run row26376Orientation.signs 2 0x82618621))).map Grid.toRows)
private def box26376_11_gram27_run32 : Option (Grid 12) := box26376_11_gram27_run32Rows.map Grid.ofRows
private theorem box26376_11_gram27_run32_eq : (box26376_11_gram27_run0.bind (run row26376Orientation.signs 2 0x82618621)) = box26376_11_gram27_run32 := by decide +kernel

private theorem box26376_11_gram27_run : box26376_11_gram25_right.bind (run row26376Orientation.signs 34 0x8261862182902130321032b992a7a297619496b386b38043a2b192b1ba81b261826121b0b210a9b8a1b598a563b490b4619498b396b385b384b381b3b95353b1b431b031) = box26376_11_gram27_run32 :=
  run_from_eq row26376Orientation.signs 32 2 0x8261862182902130321032b992a7a297619496b386b38043a2b192b1ba81b261826121b0b210a9b8a1b598a563b490b4619498b396b385b384b381b3b95353b1b431b031 box26376_11_gram27_run0_eq (box26376_11_gram27_run32_eq)

def box26376_11_gram27 : Tree 12 := .close 34 0x8261862182902130321032b992a7a297619496b386b38043a2b192b1ba81b261826121b0b210a9b8a1b598a563b490b4619498b396b385b384b381b3b95353b1b431b031
private theorem box26376_11_gram27_checked : box26376_11_gram27.checkToFrom row26376Orientation.signs (fun _ => false) box26376_11_gram25_right = true :=
  Tree.checkToFrom_close_eq box26376_11_gram27_run (by decide +kernel)

def box26376_11_gram25 : Tree 12 := .split 24 0x98b185b1984085baa3b8ba5398538543804386b1ba81a39563b490b484b391b381b3b953a9b154b153b1ba81b431b031 3 11 (-54968978495448) box26376_11_gram26 box26376_11_gram27
private theorem box26376_11_gram25_checked : box26376_11_gram25.checkToFrom row26376Orientation.signs (fun _ => false) box26376_11_gram24_left = true :=
  Tree.checkToFrom_split_eq box26376_11_gram25_run box26376_11_gram25_left_eq box26376_11_gram25_right_eq box26376_11_gram26_checked box26376_11_gram27_checked

private def box26376_11_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_11_gram24_right.bind (run row26376Orientation.signs 18 0x98b1985385b18561a395a9b186b1ba8181b3814365b161b584b391b3b95353b1b261b431))).map Grid.toRows)
private def box26376_11_gram28_run0 : Option (Grid 12) := box26376_11_gram28_run0Rows.map Grid.ofRows
private theorem box26376_11_gram28_run0_eq : (box26376_11_gram24_right.bind (run row26376Orientation.signs 18 0x98b1985385b18561a395a9b186b1ba8181b3814365b161b584b391b3b95353b1b261b431)) = box26376_11_gram28_run0 := by decide +kernel

private theorem box26376_11_gram28_run : box26376_11_gram24_right.bind (run row26376Orientation.signs 18 0x98b1985385b18561a395a9b186b1ba8181b3814365b161b584b391b3b95353b1b261b431) = box26376_11_gram28_run0 :=
  box26376_11_gram28_run0_eq

private def box26376_11_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_11_gram28_run0 0 0 3 11 (-54968978495448) false).map Grid.toRows)
private def box26376_11_gram28_left : Option (Grid 12) := box26376_11_gram28_leftRows.map Grid.ofRows
private theorem box26376_11_gram28_left_eq : splitChild? row26376Orientation.signs box26376_11_gram28_run0 0 0 3 11 (-54968978495448) false = box26376_11_gram28_left := by decide +kernel

private def box26376_11_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_11_gram28_run0 0 0 3 11 (-54968978495448) true).map Grid.toRows)
private def box26376_11_gram28_right : Option (Grid 12) := box26376_11_gram28_rightRows.map Grid.ofRows
private theorem box26376_11_gram28_right_eq : splitChild? row26376Orientation.signs box26376_11_gram28_run0 0 0 3 11 (-54968978495448) true = box26376_11_gram28_right := by decide +kernel

private def box26376_11_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_11_gram28_left.bind (run row26376Orientation.signs 32 0xb76171b0b790b7607650b720762075a9719870986094a9b398b396b365b380436072706287a176a150415490b290a6b896b8a3b87198709892a7a297a1b5b9a591a563946094a9b398b396b38493ba83ba539043804387a1849087b971b9b7a9a9b896b8a3b893b8b79892a7a297a1b5b9a5b7a571a5a395a9b398b386b3ba83ba53b953a6539053914390438043904175a9a9b8a3b893b898a5a39563b498b385b384b391b381b3ba53b95363b153b150b1b431b031))).map Grid.toRows)
private def box26376_11_gram29_run0 : Option (Grid 12) := box26376_11_gram29_run0Rows.map Grid.ofRows
private theorem box26376_11_gram29_run0_eq : (box26376_11_gram28_left.bind (run row26376Orientation.signs 32 0xb76171b0b790b7607650b720762075a9719870986094a9b398b396b365b380436072706287a176a150415490b290a6b896b8a3b87198709892a7a297a1b5b9a591a563946094a9b398b396b38493ba83ba539043804387a1849087b971b9b7a9a9b896b8a3b893b8b79892a7a297a1b5b9a5b7a571a5a395a9b398b386b3ba83ba53b953a6539053914390438043904175a9a9b8a3b893b898a5a39563b498b385b384b391b381b3ba53b95363b153b150b1b431b031)) = box26376_11_gram29_run0 := by decide +kernel

private def box26376_11_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_11_gram29_run0.bind (run row26376Orientation.signs 32 0xb76171b0b790b7607650b720762075a9719870986094a9b398b396b365b380436072706287a176a150415490b290a6b896b8a3b87198709892a7a297a1b5b9a591a563946094a9b398b396b38493ba83ba539043804387a1849087b971b9b7a9a9b896b8a3b893b8b79892a7a297a1b5b9a5b7a571a5))).map Grid.toRows)
private def box26376_11_gram29_run32 : Option (Grid 12) := box26376_11_gram29_run32Rows.map Grid.ofRows
private theorem box26376_11_gram29_run32_eq : (box26376_11_gram29_run0.bind (run row26376Orientation.signs 32 0xb76171b0b790b7607650b720762075a9719870986094a9b398b396b365b380436072706287a176a150415490b290a6b896b8a3b87198709892a7a297a1b5b9a591a563946094a9b398b396b38493ba83ba539043804387a1849087b971b9b7a9a9b896b8a3b893b8b79892a7a297a1b5b9a5b7a571a5)) = box26376_11_gram29_run32 := by decide +kernel

private def box26376_11_gram29_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_11_gram29_run32.bind (run row26376Orientation.signs 27 0xb76171b0b790b7607650b720762075a9719870986094a9b398b396b365b380436072706287a176a150415490b290a6b896b8a3b87198))).map Grid.toRows)
private def box26376_11_gram29_run64 : Option (Grid 12) := box26376_11_gram29_run64Rows.map Grid.ofRows
private theorem box26376_11_gram29_run64_eq : (box26376_11_gram29_run32.bind (run row26376Orientation.signs 27 0xb76171b0b790b7607650b720762075a9719870986094a9b398b396b365b380436072706287a176a150415490b290a6b896b8a3b87198)) = box26376_11_gram29_run64 := by decide +kernel

private theorem box26376_11_gram29_run : box26376_11_gram28_left.bind (run row26376Orientation.signs 91 0xb76171b0b790b7607650b720762075a9719870986094a9b398b396b365b380436072706287a176a150415490b290a6b896b8a3b87198709892a7a297a1b5b9a591a563946094a9b398b396b38493ba83ba539043804387a1849087b971b9b7a9a9b896b8a3b893b8b79892a7a297a1b5b9a5b7a571a5a395a9b398b386b3ba83ba53b953a6539053914390438043904175a9a9b8a3b893b898a5a39563b498b385b384b391b381b3ba53b95363b153b150b1b431b031) = box26376_11_gram29_run64 :=
  run_from_eq row26376Orientation.signs 32 59 0xb76171b0b790b7607650b720762075a9719870986094a9b398b396b365b380436072706287a176a150415490b290a6b896b8a3b87198709892a7a297a1b5b9a591a563946094a9b398b396b38493ba83ba539043804387a1849087b971b9b7a9a9b896b8a3b893b8b79892a7a297a1b5b9a5b7a571a5a395a9b398b386b3ba83ba53b953a6539053914390438043904175a9a9b8a3b893b898a5a39563b498b385b384b391b381b3ba53b95363b153b150b1b431b031 box26376_11_gram29_run0_eq (run_from_eq row26376Orientation.signs 32 27 0xb76171b0b790b7607650b720762075a9719870986094a9b398b396b365b380436072706287a176a150415490b290a6b896b8a3b87198709892a7a297a1b5b9a591a563946094a9b398b396b38493ba83ba539043804387a1849087b971b9b7a9a9b896b8a3b893b8b79892a7a297a1b5b9a5b7a571a5 box26376_11_gram29_run32_eq (box26376_11_gram29_run64_eq))

def box26376_11_gram29 : Tree 12 := .close 91 0xb76171b0b790b7607650b720762075a9719870986094a9b398b396b365b380436072706287a176a150415490b290a6b896b8a3b87198709892a7a297a1b5b9a591a563946094a9b398b396b38493ba83ba539043804387a1849087b971b9b7a9a9b896b8a3b893b8b79892a7a297a1b5b9a5b7a571a5a395a9b398b386b3ba83ba53b953a6539053914390438043904175a9a9b8a3b893b898a5a39563b498b385b384b391b381b3ba53b95363b153b150b1b431b031
private theorem box26376_11_gram29_checked : box26376_11_gram29.checkToFrom row26376Orientation.signs (fun _ => false) box26376_11_gram28_left = true :=
  Tree.checkToFrom_close_eq box26376_11_gram29_run (by decide +kernel)

private def box26376_11_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_11_gram28_right.bind (run row26376Orientation.signs 32 0x312032b621a6b293b261a6213290928032802130321092a7a29732b6b2a182a1a261826190419280218092a7a29791a582619280218092a7a297a1b5ba83a6818261a9b8a6b8a3b892a7a29782b6a1b586b3ba83ba53a6538043904121b0a9b898a5a39563b498b385b384b391b381b3b95363b153b1b431b031))).map Grid.toRows)
private def box26376_11_gram30_run0 : Option (Grid 12) := box26376_11_gram30_run0Rows.map Grid.ofRows
private theorem box26376_11_gram30_run0_eq : (box26376_11_gram28_right.bind (run row26376Orientation.signs 32 0x312032b621a6b293b261a6213290928032802130321092a7a29732b6b2a182a1a261826190419280218092a7a29791a582619280218092a7a297a1b5ba83a6818261a9b8a6b8a3b892a7a29782b6a1b586b3ba83ba53a6538043904121b0a9b898a5a39563b498b385b384b391b381b3b95363b153b1b431b031)) = box26376_11_gram30_run0 := by decide +kernel

private def box26376_11_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_11_gram30_run0.bind (run row26376Orientation.signs 29 0x312032b621a6b293b261a6213290928032802130321092a7a29732b6b2a182a1a261826190419280218092a7a29791a582619280218092a7a297))).map Grid.toRows)
private def box26376_11_gram30_run32 : Option (Grid 12) := box26376_11_gram30_run32Rows.map Grid.ofRows
private theorem box26376_11_gram30_run32_eq : (box26376_11_gram30_run0.bind (run row26376Orientation.signs 29 0x312032b621a6b293b261a6213290928032802130321092a7a29732b6b2a182a1a261826190419280218092a7a29791a582619280218092a7a297)) = box26376_11_gram30_run32 := by decide +kernel

private theorem box26376_11_gram30_run : box26376_11_gram28_right.bind (run row26376Orientation.signs 61 0x312032b621a6b293b261a6213290928032802130321092a7a29732b6b2a182a1a261826190419280218092a7a29791a582619280218092a7a297a1b5ba83a6818261a9b8a6b8a3b892a7a29782b6a1b586b3ba83ba53a6538043904121b0a9b898a5a39563b498b385b384b391b381b3b95363b153b1b431b031) = box26376_11_gram30_run32 :=
  run_from_eq row26376Orientation.signs 32 29 0x312032b621a6b293b261a6213290928032802130321092a7a29732b6b2a182a1a261826190419280218092a7a29791a582619280218092a7a297a1b5ba83a6818261a9b8a6b8a3b892a7a29782b6a1b586b3ba83ba53a6538043904121b0a9b898a5a39563b498b385b384b391b381b3b95363b153b1b431b031 box26376_11_gram30_run0_eq (box26376_11_gram30_run32_eq)

def box26376_11_gram30 : Tree 12 := .close 61 0x312032b621a6b293b261a6213290928032802130321092a7a29732b6b2a182a1a261826190419280218092a7a29791a582619280218092a7a297a1b5ba83a6818261a9b8a6b8a3b892a7a29782b6a1b586b3ba83ba53a6538043904121b0a9b898a5a39563b498b385b384b391b381b3b95363b153b1b431b031
private theorem box26376_11_gram30_checked : box26376_11_gram30.checkToFrom row26376Orientation.signs (fun _ => false) box26376_11_gram28_right = true :=
  Tree.checkToFrom_close_eq box26376_11_gram30_run (by decide +kernel)

def box26376_11_gram28 : Tree 12 := .split 18 0x98b1985385b18561a395a9b186b1ba8181b3814365b161b584b391b3b95353b1b261b431 3 11 (-54968978495448) box26376_11_gram29 box26376_11_gram30
private theorem box26376_11_gram28_checked : box26376_11_gram28.checkToFrom row26376Orientation.signs (fun _ => false) box26376_11_gram24_right = true :=
  Tree.checkToFrom_split_eq box26376_11_gram28_run box26376_11_gram28_left_eq box26376_11_gram28_right_eq box26376_11_gram29_checked box26376_11_gram30_checked

def box26376_11_gram24 : Tree 12 := .split 0 0x0 1 11 (99487009378140) box26376_11_gram25 box26376_11_gram28
private theorem box26376_11_gram24_checked : box26376_11_gram24.checkToFrom row26376Orientation.signs (fun _ => false) box26376_11_gram23_left = true :=
  Tree.checkToFrom_split_eq box26376_11_gram24_run box26376_11_gram24_left_eq box26376_11_gram24_right_eq box26376_11_gram25_checked box26376_11_gram28_checked

private def box26376_11_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_11_gram23_right.bind (run row26376Orientation.signs 4 0xa0b580b350b1b031))).map Grid.toRows)
private def box26376_11_gram31_run0 : Option (Grid 12) := box26376_11_gram31_run0Rows.map Grid.ofRows
private theorem box26376_11_gram31_run0_eq : (box26376_11_gram23_right.bind (run row26376Orientation.signs 4 0xa0b580b350b1b031)) = box26376_11_gram31_run0 := by decide +kernel

private theorem box26376_11_gram31_run : box26376_11_gram23_right.bind (run row26376Orientation.signs 4 0xa0b580b350b1b031) = box26376_11_gram31_run0 :=
  box26376_11_gram31_run0_eq

private def box26376_11_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_11_gram31_run0 0 0 1 11 (99487009378140) false).map Grid.toRows)
private def box26376_11_gram31_left : Option (Grid 12) := box26376_11_gram31_leftRows.map Grid.ofRows
private theorem box26376_11_gram31_left_eq : splitChild? row26376Orientation.signs box26376_11_gram31_run0 0 0 1 11 (99487009378140) false = box26376_11_gram31_left := by decide +kernel

private def box26376_11_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_11_gram31_run0 0 0 1 11 (99487009378140) true).map Grid.toRows)
private def box26376_11_gram31_right : Option (Grid 12) := box26376_11_gram31_rightRows.map Grid.ofRows
private theorem box26376_11_gram31_right_eq : splitChild? row26376Orientation.signs box26376_11_gram31_run0 0 0 1 11 (99487009378140) true = box26376_11_gram31_right := by decide +kernel

private def box26376_11_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_11_gram31_left.bind (run row26376Orientation.signs 29 0x321032b921a892a7a29782b686b3a9b186b1a2b192b1b26121404230321042b632b6619496b391b3b95321b0b21063b453b1ba81b431b03121b0))).map Grid.toRows)
private def box26376_11_gram32_run0 : Option (Grid 12) := box26376_11_gram32_run0Rows.map Grid.ofRows
private theorem box26376_11_gram32_run0_eq : (box26376_11_gram31_left.bind (run row26376Orientation.signs 29 0x321032b921a892a7a29782b686b3a9b186b1a2b192b1b26121404230321042b632b6619496b391b3b95321b0b21063b453b1ba81b431b03121b0)) = box26376_11_gram32_run0 := by decide +kernel

private theorem box26376_11_gram32_run : box26376_11_gram31_left.bind (run row26376Orientation.signs 29 0x321032b921a892a7a29782b686b3a9b186b1a2b192b1b26121404230321042b632b6619496b391b3b95321b0b21063b453b1ba81b431b03121b0) = box26376_11_gram32_run0 :=
  box26376_11_gram32_run0_eq

def box26376_11_gram32 : Tree 12 := .close 29 0x321032b921a892a7a29782b686b3a9b186b1a2b192b1b26121404230321042b632b6619496b391b3b95321b0b21063b453b1ba81b431b03121b0
private theorem box26376_11_gram32_checked : box26376_11_gram32.checkToFrom row26376Orientation.signs (fun _ => false) box26376_11_gram31_left = true :=
  Tree.checkToFrom_close_eq box26376_11_gram32_run (by decide +kernel)

private def box26376_11_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_11_gram31_right.bind (run row26376Orientation.signs 32 0xb26121b0b26121b0b26121b0b26121b0b26121b0b26121b0b26121b0b26121b0b26121b0b26121b08043b26121b0a6b861b563b484b386b1a0b1b261b431b031))).map Grid.toRows)
private def box26376_11_gram33_run0 : Option (Grid 12) := box26376_11_gram33_run0Rows.map Grid.ofRows
private theorem box26376_11_gram33_run0_eq : (box26376_11_gram31_right.bind (run row26376Orientation.signs 32 0xb26121b0b26121b0b26121b0b26121b0b26121b0b26121b0b26121b0b26121b0b26121b0b26121b08043b26121b0a6b861b563b484b386b1a0b1b261b431b031)) = box26376_11_gram33_run0 := by decide +kernel

private theorem box26376_11_gram33_run : box26376_11_gram31_right.bind (run row26376Orientation.signs 32 0xb26121b0b26121b0b26121b0b26121b0b26121b0b26121b0b26121b0b26121b0b26121b0b26121b08043b26121b0a6b861b563b484b386b1a0b1b261b431b031) = box26376_11_gram33_run0 :=
  box26376_11_gram33_run0_eq

private def box26376_11_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_11_gram33_run0 0 0 3 11 (-35320306435215) false).map Grid.toRows)
private def box26376_11_gram33_left : Option (Grid 12) := box26376_11_gram33_leftRows.map Grid.ofRows
private theorem box26376_11_gram33_left_eq : splitChild? row26376Orientation.signs box26376_11_gram33_run0 0 0 3 11 (-35320306435215) false = box26376_11_gram33_left := by decide +kernel

private def box26376_11_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_11_gram33_run0 0 0 3 11 (-35320306435215) true).map Grid.toRows)
private def box26376_11_gram33_right : Option (Grid 12) := box26376_11_gram33_rightRows.map Grid.ofRows
private theorem box26376_11_gram33_right_eq : splitChild? row26376Orientation.signs box26376_11_gram33_run0 0 0 3 11 (-35320306435215) true = box26376_11_gram33_right := by decide +kernel

private def box26376_11_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_11_gram33_left.bind (run row26376Orientation.signs 32 0xa092a972a06292b1a0b1a681a281ba61b2618261a62186216021b29082902130321032b992a7a297a1b5a9b3ba53925382a1ba81a681a281b2618261526121b082a03210a297a3b598a5a39586b385b365b381438043a9b185b192b1a0b1ba81a0818561b261603121b082b632b663b490b465b384b391b381b3b95363b153b1b261b431b03121b0))).map Grid.toRows)
private def box26376_11_gram34_run0 : Option (Grid 12) := box26376_11_gram34_run0Rows.map Grid.ofRows
private theorem box26376_11_gram34_run0_eq : (box26376_11_gram33_left.bind (run row26376Orientation.signs 32 0xa092a972a06292b1a0b1a681a281ba61b2618261a62186216021b29082902130321032b992a7a297a1b5a9b3ba53925382a1ba81a681a281b2618261526121b082a03210a297a3b598a5a39586b385b365b381438043a9b185b192b1a0b1ba81a0818561b261603121b082b632b663b490b465b384b391b381b3b95363b153b1b261b431b03121b0)) = box26376_11_gram34_run0 := by decide +kernel

private def box26376_11_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_11_gram34_run0.bind (run row26376Orientation.signs 32 0xa092a972a06292b1a0b1a681a281ba61b2618261a62186216021b29082902130321032b992a7a297a1b5a9b3ba53925382a1ba81a681a281b2618261526121b082a03210a297a3b5))).map Grid.toRows)
private def box26376_11_gram34_run32 : Option (Grid 12) := box26376_11_gram34_run32Rows.map Grid.ofRows
private theorem box26376_11_gram34_run32_eq : (box26376_11_gram34_run0.bind (run row26376Orientation.signs 32 0xa092a972a06292b1a0b1a681a281ba61b2618261a62186216021b29082902130321032b992a7a297a1b5a9b3ba53925382a1ba81a681a281b2618261526121b082a03210a297a3b5)) = box26376_11_gram34_run32 := by decide +kernel

private def box26376_11_gram34_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_11_gram34_run32.bind (run row26376Orientation.signs 4 0xa092a972a06292b1))).map Grid.toRows)
private def box26376_11_gram34_run64 : Option (Grid 12) := box26376_11_gram34_run64Rows.map Grid.ofRows
private theorem box26376_11_gram34_run64_eq : (box26376_11_gram34_run32.bind (run row26376Orientation.signs 4 0xa092a972a06292b1)) = box26376_11_gram34_run64 := by decide +kernel

private theorem box26376_11_gram34_run : box26376_11_gram33_left.bind (run row26376Orientation.signs 68 0xa092a972a06292b1a0b1a681a281ba61b2618261a62186216021b29082902130321032b992a7a297a1b5a9b3ba53925382a1ba81a681a281b2618261526121b082a03210a297a3b598a5a39586b385b365b381438043a9b185b192b1a0b1ba81a0818561b261603121b082b632b663b490b465b384b391b381b3b95363b153b1b261b431b03121b0) = box26376_11_gram34_run64 :=
  run_from_eq row26376Orientation.signs 32 36 0xa092a972a06292b1a0b1a681a281ba61b2618261a62186216021b29082902130321032b992a7a297a1b5a9b3ba53925382a1ba81a681a281b2618261526121b082a03210a297a3b598a5a39586b385b365b381438043a9b185b192b1a0b1ba81a0818561b261603121b082b632b663b490b465b384b391b381b3b95363b153b1b261b431b03121b0 box26376_11_gram34_run0_eq (run_from_eq row26376Orientation.signs 32 4 0xa092a972a06292b1a0b1a681a281ba61b2618261a62186216021b29082902130321032b992a7a297a1b5a9b3ba53925382a1ba81a681a281b2618261526121b082a03210a297a3b5 box26376_11_gram34_run32_eq (box26376_11_gram34_run64_eq))

def box26376_11_gram34 : Tree 12 := .close 68 0xa092a972a06292b1a0b1a681a281ba61b2618261a62186216021b29082902130321032b992a7a297a1b5a9b3ba53925382a1ba81a681a281b2618261526121b082a03210a297a3b598a5a39586b385b365b381438043a9b185b192b1a0b1ba81a0818561b261603121b082b632b663b490b465b384b391b381b3b95363b153b1b261b431b03121b0
private theorem box26376_11_gram34_checked : box26376_11_gram34.checkToFrom row26376Orientation.signs (fun _ => false) box26376_11_gram33_left = true :=
  Tree.checkToFrom_close_eq box26376_11_gram34_run (by decide +kernel)

private def box26376_11_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_11_gram33_right.bind (run row26376Orientation.signs 32 0xb06460a2a062a681a281a08160212140a29782b6a165a06592b3b2614231a621214042303210a29792b3a9b1ba81a681b2612130321042b632b686b365b382b391b3b953603121b0b210321093b463b480b353b150b1b261b431b03121b0))).map Grid.toRows)
private def box26376_11_gram35_run0 : Option (Grid 12) := box26376_11_gram35_run0Rows.map Grid.ofRows
private theorem box26376_11_gram35_run0_eq : (box26376_11_gram33_right.bind (run row26376Orientation.signs 32 0xb06460a2a062a681a281a08160212140a29782b6a165a06592b3b2614231a621214042303210a29792b3a9b1ba81a681b2612130321042b632b686b365b382b391b3b953603121b0b210321093b463b480b353b150b1b261b431b03121b0)) = box26376_11_gram35_run0 := by decide +kernel

private def box26376_11_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_11_gram35_run0.bind (run row26376Orientation.signs 15 0xb06460a2a062a681a281a08160212140a29782b6a165a06592b3b2614231))).map Grid.toRows)
private def box26376_11_gram35_run32 : Option (Grid 12) := box26376_11_gram35_run32Rows.map Grid.ofRows
private theorem box26376_11_gram35_run32_eq : (box26376_11_gram35_run0.bind (run row26376Orientation.signs 15 0xb06460a2a062a681a281a08160212140a29782b6a165a06592b3b2614231)) = box26376_11_gram35_run32 := by decide +kernel

private theorem box26376_11_gram35_run : box26376_11_gram33_right.bind (run row26376Orientation.signs 47 0xb06460a2a062a681a281a08160212140a29782b6a165a06592b3b2614231a621214042303210a29792b3a9b1ba81a681b2612130321042b632b686b365b382b391b3b953603121b0b210321093b463b480b353b150b1b261b431b03121b0) = box26376_11_gram35_run32 :=
  run_from_eq row26376Orientation.signs 32 15 0xb06460a2a062a681a281a08160212140a29782b6a165a06592b3b2614231a621214042303210a29792b3a9b1ba81a681b2612130321042b632b686b365b382b391b3b953603121b0b210321093b463b480b353b150b1b261b431b03121b0 box26376_11_gram35_run0_eq (box26376_11_gram35_run32_eq)

def box26376_11_gram35 : Tree 12 := .close 47 0xb06460a2a062a681a281a08160212140a29782b6a165a06592b3b2614231a621214042303210a29792b3a9b1ba81a681b2612130321042b632b686b365b382b391b3b953603121b0b210321093b463b480b353b150b1b261b431b03121b0
private theorem box26376_11_gram35_checked : box26376_11_gram35.checkToFrom row26376Orientation.signs (fun _ => false) box26376_11_gram33_right = true :=
  Tree.checkToFrom_close_eq box26376_11_gram35_run (by decide +kernel)

def box26376_11_gram33 : Tree 12 := .split 32 0xb26121b0b26121b0b26121b0b26121b0b26121b0b26121b0b26121b0b26121b0b26121b0b26121b08043b26121b0a6b861b563b484b386b1a0b1b261b431b031 3 11 (-35320306435215) box26376_11_gram34 box26376_11_gram35
private theorem box26376_11_gram33_checked : box26376_11_gram33.checkToFrom row26376Orientation.signs (fun _ => false) box26376_11_gram31_right = true :=
  Tree.checkToFrom_split_eq box26376_11_gram33_run box26376_11_gram33_left_eq box26376_11_gram33_right_eq box26376_11_gram34_checked box26376_11_gram35_checked

def box26376_11_gram31 : Tree 12 := .split 4 0xa0b580b350b1b031 1 11 (99487009378140) box26376_11_gram32 box26376_11_gram33
private theorem box26376_11_gram31_checked : box26376_11_gram31.checkToFrom row26376Orientation.signs (fun _ => false) box26376_11_gram23_right = true :=
  Tree.checkToFrom_split_eq box26376_11_gram31_run box26376_11_gram31_left_eq box26376_11_gram31_right_eq box26376_11_gram32_checked box26376_11_gram33_checked

def box26376_11_gram23 : Tree 12 := .split 0 0x0 3 11 (-45144642465331) box26376_11_gram24 box26376_11_gram31
theorem box26376_11_gram23_checked : box26376_11_gram23.checkToFrom row26376Orientation.signs (fun _ => false) box26376_11_gram22_left = true :=
  Tree.checkToFrom_split_eq box26376_11_gram23_run box26376_11_gram23_left_eq box26376_11_gram23_right_eq box26376_11_gram24_checked box26376_11_gram31_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
