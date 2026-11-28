module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26376Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26376Box12.Bounds

/-! # Gram checks for row 26376 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box26376_12_gram25_run : box26376_12_gram24_left.bind (run row26376Orientation.signs 0 0x0) = box26376_12_gram24_left :=
  run_from_zero row26376Orientation.signs 0 box26376_12_gram24_left

private def box26376_12_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_12_gram24_left 0 0 3 11 (-45983688587637) false).map Grid.toRows)
private def box26376_12_gram25_left : Option (Grid 12) := box26376_12_gram25_leftRows.map Grid.ofRows
private theorem box26376_12_gram25_left_eq : splitChild? row26376Orientation.signs box26376_12_gram24_left 0 0 3 11 (-45983688587637) false = box26376_12_gram25_left := by decide +kernel

private def box26376_12_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_12_gram24_left 0 0 3 11 (-45983688587637) true).map Grid.toRows)
private def box26376_12_gram25_right : Option (Grid 12) := box26376_12_gram25_rightRows.map Grid.ofRows
private theorem box26376_12_gram25_right_eq : splitChild? row26376Orientation.signs box26376_12_gram24_left 0 0 3 11 (-45983688587637) true = box26376_12_gram25_right := by decide +kernel

private def box26376_12_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_12_gram25_left.bind (run row26376Orientation.signs 4 0xa0b591b350b1b031))).map Grid.toRows)
private def box26376_12_gram26_run0 : Option (Grid 12) := box26376_12_gram26_run0Rows.map Grid.ofRows
private theorem box26376_12_gram26_run0_eq : (box26376_12_gram25_left.bind (run row26376Orientation.signs 4 0xa0b591b350b1b031)) = box26376_12_gram26_run0 := by decide +kernel

private theorem box26376_12_gram26_run : box26376_12_gram25_left.bind (run row26376Orientation.signs 4 0xa0b591b350b1b031) = box26376_12_gram26_run0 :=
  box26376_12_gram26_run0_eq

private def box26376_12_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_12_gram26_run0 0 0 1 11 (99801937108143) false).map Grid.toRows)
private def box26376_12_gram26_left : Option (Grid 12) := box26376_12_gram26_leftRows.map Grid.ofRows
private theorem box26376_12_gram26_left_eq : splitChild? row26376Orientation.signs box26376_12_gram26_run0 0 0 1 11 (99801937108143) false = box26376_12_gram26_left := by decide +kernel

private def box26376_12_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_12_gram26_run0 0 0 1 11 (99801937108143) true).map Grid.toRows)
private def box26376_12_gram26_right : Option (Grid 12) := box26376_12_gram26_rightRows.map Grid.ofRows
private theorem box26376_12_gram26_right_eq : splitChild? row26376Orientation.signs box26376_12_gram26_run0 0 0 1 11 (99801937108143) true = box26376_12_gram26_right := by decide +kernel

private def box26376_12_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_12_gram26_left.bind (run row26376Orientation.signs 26 0x92a798b185b1984085baa3b898a5ba5385438043a9b186b1ba81a39563b490b484b391b381b3b953a9b154b153b1ba81b431b031))).map Grid.toRows)
private def box26376_12_gram27_run0 : Option (Grid 12) := box26376_12_gram27_run0Rows.map Grid.ofRows
private theorem box26376_12_gram27_run0_eq : (box26376_12_gram26_left.bind (run row26376Orientation.signs 26 0x92a798b185b1984085baa3b898a5ba5385438043a9b186b1ba81a39563b490b484b391b381b3b953a9b154b153b1ba81b431b031)) = box26376_12_gram27_run0 := by decide +kernel

private theorem box26376_12_gram27_run : box26376_12_gram26_left.bind (run row26376Orientation.signs 26 0x92a798b185b1984085baa3b898a5ba5385438043a9b186b1ba81a39563b490b484b391b381b3b953a9b154b153b1ba81b431b031) = box26376_12_gram27_run0 :=
  box26376_12_gram27_run0_eq

private def box26376_12_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_12_gram27_run0 0 0 3 11 (-55681452139227) false).map Grid.toRows)
private def box26376_12_gram27_left : Option (Grid 12) := box26376_12_gram27_leftRows.map Grid.ofRows
private theorem box26376_12_gram27_left_eq : splitChild? row26376Orientation.signs box26376_12_gram27_run0 0 0 3 11 (-55681452139227) false = box26376_12_gram27_left := by decide +kernel

private def box26376_12_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_12_gram27_run0 0 0 3 11 (-55681452139227) true).map Grid.toRows)
private def box26376_12_gram27_right : Option (Grid 12) := box26376_12_gram27_rightRows.map Grid.ofRows
private theorem box26376_12_gram27_right_eq : splitChild? row26376Orientation.signs box26376_12_gram27_run0 0 0 3 11 (-55681452139227) true = box26376_12_gram27_right := by decide +kernel

private def box26376_12_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_12_gram27_left.bind (run row26376Orientation.signs 32 0x321032b9219892a7a297b9a5a9b398b3ba8392b182a1b261a2618261a651b290a3b892a7a297a1b5b9a591a56194a9b3a6b396b386b3ba83ba53b9539043904121b0a3b893b892a7a29782b6a6b5a1b5b9a598a5a395a98563b498b385b381b3ba83ba5363b153b1b431b031))).map Grid.toRows)
private def box26376_12_gram28_run0 : Option (Grid 12) := box26376_12_gram28_run0Rows.map Grid.ofRows
private theorem box26376_12_gram28_run0_eq : (box26376_12_gram27_left.bind (run row26376Orientation.signs 32 0x321032b9219892a7a297b9a5a9b398b3ba8392b182a1b261a2618261a651b290a3b892a7a297a1b5b9a591a56194a9b3a6b396b386b3ba83ba53b9539043904121b0a3b893b892a7a29782b6a6b5a1b5b9a598a5a395a98563b498b385b381b3ba83ba5363b153b1b431b031)) = box26376_12_gram28_run0 := by decide +kernel

private def box26376_12_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_12_gram28_run0.bind (run row26376Orientation.signs 22 0x321032b9219892a7a297b9a5a9b398b3ba8392b182a1b261a2618261a651b290a3b892a7a297a1b5b9a591a5))).map Grid.toRows)
private def box26376_12_gram28_run32 : Option (Grid 12) := box26376_12_gram28_run32Rows.map Grid.ofRows
private theorem box26376_12_gram28_run32_eq : (box26376_12_gram28_run0.bind (run row26376Orientation.signs 22 0x321032b9219892a7a297b9a5a9b398b3ba8392b182a1b261a2618261a651b290a3b892a7a297a1b5b9a591a5)) = box26376_12_gram28_run32 := by decide +kernel

private theorem box26376_12_gram28_run : box26376_12_gram27_left.bind (run row26376Orientation.signs 54 0x321032b9219892a7a297b9a5a9b398b3ba8392b182a1b261a2618261a651b290a3b892a7a297a1b5b9a591a56194a9b3a6b396b386b3ba83ba53b9539043904121b0a3b893b892a7a29782b6a6b5a1b5b9a598a5a395a98563b498b385b381b3ba83ba5363b153b1b431b031) = box26376_12_gram28_run32 :=
  run_from_eq row26376Orientation.signs 32 22 0x321032b9219892a7a297b9a5a9b398b3ba8392b182a1b261a2618261a651b290a3b892a7a297a1b5b9a591a56194a9b3a6b396b386b3ba83ba53b9539043904121b0a3b893b892a7a29782b6a6b5a1b5b9a598a5a395a98563b498b385b381b3ba83ba5363b153b1b431b031 box26376_12_gram28_run0_eq (box26376_12_gram28_run32_eq)

def box26376_12_gram28 : Tree 12 := .close 54 0x321032b9219892a7a297b9a5a9b398b3ba8392b182a1b261a2618261a651b290a3b892a7a297a1b5b9a591a56194a9b3a6b396b386b3ba83ba53b9539043904121b0a3b893b892a7a29782b6a6b5a1b5b9a598a5a395a98563b498b385b381b3ba83ba5363b153b1b431b031
private theorem box26376_12_gram28_checked : box26376_12_gram28.checkToFrom row26376Orientation.signs (fun _ => false) box26376_12_gram27_left = true :=
  Tree.checkToFrom_close_eq box26376_12_gram28_run (by decide +kernel)

private def box26376_12_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_12_gram27_right.bind (run row26376Orientation.signs 32 0xa064a4b3a48360a2a062a681a281a08182616031a62121b082a0a297a3b5a1b56194a6b396b386b3ba538143804392b1a0b1ba81b26121b0b210a9b8a6b892a7a29782b698a5a395a98593b463b4619498b396b385b384b391b381b3b95353b1b431b031))).map Grid.toRows)
private def box26376_12_gram29_run0 : Option (Grid 12) := box26376_12_gram29_run0Rows.map Grid.ofRows
private theorem box26376_12_gram29_run0_eq : (box26376_12_gram27_right.bind (run row26376Orientation.signs 32 0xa064a4b3a48360a2a062a681a281a08182616031a62121b082a0a297a3b5a1b56194a6b396b386b3ba538143804392b1a0b1ba81b26121b0b210a9b8a6b892a7a29782b698a5a395a98593b463b4619498b396b385b384b391b381b3b95353b1b431b031)) = box26376_12_gram29_run0 := by decide +kernel

private def box26376_12_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_12_gram29_run0.bind (run row26376Orientation.signs 18 0xa064a4b3a48360a2a062a681a281a08182616031a62121b082a0a297a3b5a1b56194a6b3))).map Grid.toRows)
private def box26376_12_gram29_run32 : Option (Grid 12) := box26376_12_gram29_run32Rows.map Grid.ofRows
private theorem box26376_12_gram29_run32_eq : (box26376_12_gram29_run0.bind (run row26376Orientation.signs 18 0xa064a4b3a48360a2a062a681a281a08182616031a62121b082a0a297a3b5a1b56194a6b3)) = box26376_12_gram29_run32 := by decide +kernel

private theorem box26376_12_gram29_run : box26376_12_gram27_right.bind (run row26376Orientation.signs 50 0xa064a4b3a48360a2a062a681a281a08182616031a62121b082a0a297a3b5a1b56194a6b396b386b3ba538143804392b1a0b1ba81b26121b0b210a9b8a6b892a7a29782b698a5a395a98593b463b4619498b396b385b384b391b381b3b95353b1b431b031) = box26376_12_gram29_run32 :=
  run_from_eq row26376Orientation.signs 32 18 0xa064a4b3a48360a2a062a681a281a08182616031a62121b082a0a297a3b5a1b56194a6b396b386b3ba538143804392b1a0b1ba81b26121b0b210a9b8a6b892a7a29782b698a5a395a98593b463b4619498b396b385b384b391b381b3b95353b1b431b031 box26376_12_gram29_run0_eq (box26376_12_gram29_run32_eq)

def box26376_12_gram29 : Tree 12 := .close 50 0xa064a4b3a48360a2a062a681a281a08182616031a62121b082a0a297a3b5a1b56194a6b396b386b3ba538143804392b1a0b1ba81b26121b0b210a9b8a6b892a7a29782b698a5a395a98593b463b4619498b396b385b384b391b381b3b95353b1b431b031
private theorem box26376_12_gram29_checked : box26376_12_gram29.checkToFrom row26376Orientation.signs (fun _ => false) box26376_12_gram27_right = true :=
  Tree.checkToFrom_close_eq box26376_12_gram29_run (by decide +kernel)

def box26376_12_gram27 : Tree 12 := .split 26 0x92a798b185b1984085baa3b898a5ba5385438043a9b186b1ba81a39563b490b484b391b381b3b953a9b154b153b1ba81b431b031 3 11 (-55681452139227) box26376_12_gram28 box26376_12_gram29
private theorem box26376_12_gram27_checked : box26376_12_gram27.checkToFrom row26376Orientation.signs (fun _ => false) box26376_12_gram26_left = true :=
  Tree.checkToFrom_split_eq box26376_12_gram27_run box26376_12_gram27_left_eq box26376_12_gram27_right_eq box26376_12_gram28_checked box26376_12_gram29_checked

private def box26376_12_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_12_gram26_right.bind (run row26376Orientation.signs 16 0x98b1985385b18561a395a9b186b1ba8181b3814365b161b584b3b95353b1b431))).map Grid.toRows)
private def box26376_12_gram30_run0 : Option (Grid 12) := box26376_12_gram30_run0Rows.map Grid.ofRows
private theorem box26376_12_gram30_run0_eq : (box26376_12_gram26_right.bind (run row26376Orientation.signs 16 0x98b1985385b18561a395a9b186b1ba8181b3814365b161b584b3b95353b1b431)) = box26376_12_gram30_run0 := by decide +kernel

private theorem box26376_12_gram30_run : box26376_12_gram26_right.bind (run row26376Orientation.signs 16 0x98b1985385b18561a395a9b186b1ba8181b3814365b161b584b3b95353b1b431) = box26376_12_gram30_run0 :=
  box26376_12_gram30_run0_eq

private def box26376_12_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_12_gram30_run0 0 0 3 11 (-55681452139227) false).map Grid.toRows)
private def box26376_12_gram30_left : Option (Grid 12) := box26376_12_gram30_leftRows.map Grid.ofRows
private theorem box26376_12_gram30_left_eq : splitChild? row26376Orientation.signs box26376_12_gram30_run0 0 0 3 11 (-55681452139227) false = box26376_12_gram30_left := by decide +kernel

private def box26376_12_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_12_gram30_run0 0 0 3 11 (-55681452139227) true).map Grid.toRows)
private def box26376_12_gram30_right : Option (Grid 12) := box26376_12_gram30_rightRows.map Grid.ofRows
private theorem box26376_12_gram30_right_eq : splitChild? row26376Orientation.signs box26376_12_gram30_run0 0 0 3 11 (-55681452139227) true = box26376_12_gram30_right := by decide +kernel

private def box26376_12_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_12_gram30_left.bind (run row26376Orientation.signs 32 0x9087906480436072706287a176a184907180a6b896b87198709896b386b38043706287a176a184907198b9a591a571a56394609498b396b39043804387b9b7a9a9b8a6b893b8a1b5b9a5b7a5a9b398b386b3ba83ba53b953a653905375a9a9b8a3b893b898a5a39563b498b385b384b381b3ba5363b153b150b1b431b031))).map Grid.toRows)
private def box26376_12_gram31_run0 : Option (Grid 12) := box26376_12_gram31_run0Rows.map Grid.ofRows
private theorem box26376_12_gram31_run0_eq : (box26376_12_gram30_left.bind (run row26376Orientation.signs 32 0x9087906480436072706287a176a184907180a6b896b87198709896b386b38043706287a176a184907198b9a591a571a56394609498b396b39043804387b9b7a9a9b8a6b893b8a1b5b9a5b7a5a9b398b386b3ba83ba53b953a653905375a9a9b8a3b893b898a5a39563b498b385b384b381b3ba5363b153b150b1b431b031)) = box26376_12_gram31_run0 := by decide +kernel

private def box26376_12_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_12_gram31_run0.bind (run row26376Orientation.signs 31 0x9087906480436072706287a176a184907180a6b896b87198709896b386b38043706287a176a184907198b9a591a571a56394609498b396b39043804387b9))).map Grid.toRows)
private def box26376_12_gram31_run32 : Option (Grid 12) := box26376_12_gram31_run32Rows.map Grid.ofRows
private theorem box26376_12_gram31_run32_eq : (box26376_12_gram31_run0.bind (run row26376Orientation.signs 31 0x9087906480436072706287a176a184907180a6b896b87198709896b386b38043706287a176a184907198b9a591a571a56394609498b396b39043804387b9)) = box26376_12_gram31_run32 := by decide +kernel

private theorem box26376_12_gram31_run : box26376_12_gram30_left.bind (run row26376Orientation.signs 63 0x9087906480436072706287a176a184907180a6b896b87198709896b386b38043706287a176a184907198b9a591a571a56394609498b396b39043804387b9b7a9a9b8a6b893b8a1b5b9a5b7a5a9b398b386b3ba83ba53b953a653905375a9a9b8a3b893b898a5a39563b498b385b384b381b3ba5363b153b150b1b431b031) = box26376_12_gram31_run32 :=
  run_from_eq row26376Orientation.signs 32 31 0x9087906480436072706287a176a184907180a6b896b87198709896b386b38043706287a176a184907198b9a591a571a56394609498b396b39043804387b9b7a9a9b8a6b893b8a1b5b9a5b7a5a9b398b386b3ba83ba53b953a653905375a9a9b8a3b893b898a5a39563b498b385b384b381b3ba5363b153b150b1b431b031 box26376_12_gram31_run0_eq (box26376_12_gram31_run32_eq)

def box26376_12_gram31 : Tree 12 := .close 63 0x9087906480436072706287a176a184907180a6b896b87198709896b386b38043706287a176a184907198b9a591a571a56394609498b396b39043804387b9b7a9a9b8a6b893b8a1b5b9a5b7a5a9b398b386b3ba83ba53b953a653905375a9a9b8a3b893b898a5a39563b498b385b384b381b3ba5363b153b150b1b431b031
private theorem box26376_12_gram31_checked : box26376_12_gram31.checkToFrom row26376Orientation.signs (fun _ => false) box26376_12_gram30_left = true :=
  Tree.checkToFrom_close_eq box26376_12_gram31_run (by decide +kernel)

private def box26376_12_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_12_gram30_right.bind (run row26376Orientation.signs 32 0x92a7a29792a7a29792a7a29792a7a297a0b1a0813210a9b892a7a1b565b3ba538043a0b1ba8121b0a9b898a5a39563b498b385b384b381b3b95353b1b431b031))).map Grid.toRows)
private def box26376_12_gram32_run0 : Option (Grid 12) := box26376_12_gram32_run0Rows.map Grid.ofRows
private theorem box26376_12_gram32_run0_eq : (box26376_12_gram30_right.bind (run row26376Orientation.signs 32 0x92a7a29792a7a29792a7a29792a7a297a0b1a0813210a9b892a7a1b565b3ba538043a0b1ba8121b0a9b898a5a39563b498b385b384b381b3b95353b1b431b031)) = box26376_12_gram32_run0 := by decide +kernel

private theorem box26376_12_gram32_run : box26376_12_gram30_right.bind (run row26376Orientation.signs 32 0x92a7a29792a7a29792a7a29792a7a297a0b1a0813210a9b892a7a1b565b3ba538043a0b1ba8121b0a9b898a5a39563b498b385b384b381b3b95353b1b431b031) = box26376_12_gram32_run0 :=
  box26376_12_gram32_run0_eq

private def box26376_12_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_12_gram32_run0 0 0 1 11 (106150974058947) false).map Grid.toRows)
private def box26376_12_gram32_left : Option (Grid 12) := box26376_12_gram32_leftRows.map Grid.ofRows
private theorem box26376_12_gram32_left_eq : splitChild? row26376Orientation.signs box26376_12_gram32_run0 0 0 1 11 (106150974058947) false = box26376_12_gram32_left := by decide +kernel

private def box26376_12_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_12_gram32_run0 0 0 1 11 (106150974058947) true).map Grid.toRows)
private def box26376_12_gram32_right : Option (Grid 12) := box26376_12_gram32_rightRows.map Grid.ofRows
private theorem box26376_12_gram32_right_eq : splitChild? row26376Orientation.signs box26376_12_gram32_run0 0 0 1 11 (106150974058947) true = box26376_12_gram32_right := by decide +kernel

private def box26376_12_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_12_gram32_left.bind (run row26376Orientation.signs 28 0xa2979253a281826182903250823052302130321098a5326563b490b485b365b381b35293905386b153b150b182a15261b431b03121b082a0))).map Grid.toRows)
private def box26376_12_gram33_run0 : Option (Grid 12) := box26376_12_gram33_run0Rows.map Grid.ofRows
private theorem box26376_12_gram33_run0_eq : (box26376_12_gram32_left.bind (run row26376Orientation.signs 28 0xa2979253a281826182903250823052302130321098a5326563b490b485b365b381b35293905386b153b150b182a15261b431b03121b082a0)) = box26376_12_gram33_run0 := by decide +kernel

private theorem box26376_12_gram33_run : box26376_12_gram32_left.bind (run row26376Orientation.signs 28 0xa2979253a281826182903250823052302130321098a5326563b490b485b365b381b35293905386b153b150b182a15261b431b03121b082a0) = box26376_12_gram33_run0 :=
  box26376_12_gram33_run0_eq

def box26376_12_gram33 : Tree 12 := .close 28 0xa2979253a281826182903250823052302130321098a5326563b490b485b365b381b35293905386b153b150b182a15261b431b03121b082a0
private theorem box26376_12_gram33_checked : box26376_12_gram33.checkToFrom row26376Orientation.signs (fun _ => false) box26376_12_gram32_left = true :=
  Tree.checkToFrom_close_eq box26376_12_gram33_run (by decide +kernel)

private def box26376_12_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_12_gram32_right.bind (run row26376Orientation.signs 17 0x321032b9219892a782a1b261a2618261a62121b0a6b882b661b586b381b386b1b031))).map Grid.toRows)
private def box26376_12_gram34_run0 : Option (Grid 12) := box26376_12_gram34_run0Rows.map Grid.ofRows
private theorem box26376_12_gram34_run0_eq : (box26376_12_gram32_right.bind (run row26376Orientation.signs 17 0x321032b9219892a782a1b261a2618261a62121b0a6b882b661b586b381b386b1b031)) = box26376_12_gram34_run0 := by decide +kernel

private theorem box26376_12_gram34_run : box26376_12_gram32_right.bind (run row26376Orientation.signs 17 0x321032b9219892a782a1b261a2618261a62121b0a6b882b661b586b381b386b1b031) = box26376_12_gram34_run0 :=
  box26376_12_gram34_run0_eq

def box26376_12_gram34 : Tree 12 := .close 17 0x321032b9219892a782a1b261a2618261a62121b0a6b882b661b586b381b386b1b031
private theorem box26376_12_gram34_checked : box26376_12_gram34.checkToFrom row26376Orientation.signs (fun _ => false) box26376_12_gram32_right = true :=
  Tree.checkToFrom_close_eq box26376_12_gram34_run (by decide +kernel)

def box26376_12_gram32 : Tree 12 := .split 32 0x92a7a29792a7a29792a7a29792a7a297a0b1a0813210a9b892a7a1b565b3ba538043a0b1ba8121b0a9b898a5a39563b498b385b384b381b3b95353b1b431b031 1 11 (106150974058947) box26376_12_gram33 box26376_12_gram34
private theorem box26376_12_gram32_checked : box26376_12_gram32.checkToFrom row26376Orientation.signs (fun _ => false) box26376_12_gram30_right = true :=
  Tree.checkToFrom_split_eq box26376_12_gram32_run box26376_12_gram32_left_eq box26376_12_gram32_right_eq box26376_12_gram33_checked box26376_12_gram34_checked

def box26376_12_gram30 : Tree 12 := .split 16 0x98b1985385b18561a395a9b186b1ba8181b3814365b161b584b3b95353b1b431 3 11 (-55681452139227) box26376_12_gram31 box26376_12_gram32
private theorem box26376_12_gram30_checked : box26376_12_gram30.checkToFrom row26376Orientation.signs (fun _ => false) box26376_12_gram26_right = true :=
  Tree.checkToFrom_split_eq box26376_12_gram30_run box26376_12_gram30_left_eq box26376_12_gram30_right_eq box26376_12_gram31_checked box26376_12_gram32_checked

def box26376_12_gram26 : Tree 12 := .split 4 0xa0b591b350b1b031 1 11 (99801937108143) box26376_12_gram27 box26376_12_gram30
private theorem box26376_12_gram26_checked : box26376_12_gram26.checkToFrom row26376Orientation.signs (fun _ => false) box26376_12_gram25_left = true :=
  Tree.checkToFrom_split_eq box26376_12_gram26_run box26376_12_gram26_left_eq box26376_12_gram26_right_eq box26376_12_gram27_checked box26376_12_gram30_checked

private def box26376_12_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_12_gram25_right.bind (run row26376Orientation.signs 2 0xa0b5b031))).map Grid.toRows)
private def box26376_12_gram35_run0 : Option (Grid 12) := box26376_12_gram35_run0Rows.map Grid.ofRows
private theorem box26376_12_gram35_run0_eq : (box26376_12_gram25_right.bind (run row26376Orientation.signs 2 0xa0b5b031)) = box26376_12_gram35_run0 := by decide +kernel

private theorem box26376_12_gram35_run : box26376_12_gram25_right.bind (run row26376Orientation.signs 2 0xa0b5b031) = box26376_12_gram35_run0 :=
  box26376_12_gram35_run0_eq

private def box26376_12_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_12_gram35_run0 0 0 1 11 (99801937108143) false).map Grid.toRows)
private def box26376_12_gram35_left : Option (Grid 12) := box26376_12_gram35_leftRows.map Grid.ofRows
private theorem box26376_12_gram35_left_eq : splitChild? row26376Orientation.signs box26376_12_gram35_run0 0 0 1 11 (99801937108143) false = box26376_12_gram35_left := by decide +kernel

private def box26376_12_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_12_gram35_run0 0 0 1 11 (99801937108143) true).map Grid.toRows)
private def box26376_12_gram35_right : Option (Grid 12) := box26376_12_gram35_rightRows.map Grid.ofRows
private theorem box26376_12_gram35_right_eq : splitChild? row26376Orientation.signs box26376_12_gram35_run0 0 0 1 11 (99801937108143) true = box26376_12_gram35_right := by decide +kernel

private def box26376_12_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_12_gram35_left.bind (run row26376Orientation.signs 32 0x21a8a29782b6a195a972a9b1a2b192b186a1b2a1b261ba21a62121404230321092a7a297a9b1a6b186b1a2b192b132b1b26121402130321042b632b6619496b391b3b21093b463b4b95353b1ba81b431b03121b0))).map Grid.toRows)
private def box26376_12_gram36_run0 : Option (Grid 12) := box26376_12_gram36_run0Rows.map Grid.ofRows
private theorem box26376_12_gram36_run0_eq : (box26376_12_gram35_left.bind (run row26376Orientation.signs 32 0x21a8a29782b6a195a972a9b1a2b192b186a1b2a1b261ba21a62121404230321092a7a297a9b1a6b186b1a2b192b132b1b26121402130321042b632b6619496b391b3b21093b463b4b95353b1ba81b431b03121b0)) = box26376_12_gram36_run0 := by decide +kernel

private def box26376_12_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_12_gram36_run0.bind (run row26376Orientation.signs 10 0x21a8a29782b6a195a972a9b1a2b192b186a1b2a1))).map Grid.toRows)
private def box26376_12_gram36_run32 : Option (Grid 12) := box26376_12_gram36_run32Rows.map Grid.ofRows
private theorem box26376_12_gram36_run32_eq : (box26376_12_gram36_run0.bind (run row26376Orientation.signs 10 0x21a8a29782b6a195a972a9b1a2b192b186a1b2a1)) = box26376_12_gram36_run32 := by decide +kernel

private theorem box26376_12_gram36_run : box26376_12_gram35_left.bind (run row26376Orientation.signs 42 0x21a8a29782b6a195a972a9b1a2b192b186a1b2a1b261ba21a62121404230321092a7a297a9b1a6b186b1a2b192b132b1b26121402130321042b632b6619496b391b3b21093b463b4b95353b1ba81b431b03121b0) = box26376_12_gram36_run32 :=
  run_from_eq row26376Orientation.signs 32 10 0x21a8a29782b6a195a972a9b1a2b192b186a1b2a1b261ba21a62121404230321092a7a297a9b1a6b186b1a2b192b132b1b26121402130321042b632b6619496b391b3b21093b463b4b95353b1ba81b431b03121b0 box26376_12_gram36_run0_eq (box26376_12_gram36_run32_eq)

def box26376_12_gram36 : Tree 12 := .close 42 0x21a8a29782b6a195a972a9b1a2b192b186a1b2a1b261ba21a62121404230321092a7a297a9b1a6b186b1a2b192b132b1b26121402130321042b632b6619496b391b3b21093b463b4b95353b1ba81b431b03121b0
private theorem box26376_12_gram36_checked : box26376_12_gram36.checkToFrom row26376Orientation.signs (fun _ => false) box26376_12_gram35_left = true :=
  Tree.checkToFrom_close_eq box26376_12_gram36_run (by decide +kernel)

private def box26376_12_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_12_gram35_right.bind (run row26376Orientation.signs 3 0xa6b861b586b1))).map Grid.toRows)
private def box26376_12_gram37_run0 : Option (Grid 12) := box26376_12_gram37_run0Rows.map Grid.ofRows
private theorem box26376_12_gram37_run0_eq : (box26376_12_gram35_right.bind (run row26376Orientation.signs 3 0xa6b861b586b1)) = box26376_12_gram37_run0 := by decide +kernel

private theorem box26376_12_gram37_run : box26376_12_gram35_right.bind (run row26376Orientation.signs 3 0xa6b861b586b1) = box26376_12_gram37_run0 :=
  box26376_12_gram37_run0_eq

private def box26376_12_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_12_gram37_run0 0 0 3 11 (-36285925036048) false).map Grid.toRows)
private def box26376_12_gram37_left : Option (Grid 12) := box26376_12_gram37_leftRows.map Grid.ofRows
private theorem box26376_12_gram37_left_eq : splitChild? row26376Orientation.signs box26376_12_gram37_run0 0 0 3 11 (-36285925036048) false = box26376_12_gram37_left := by decide +kernel

private def box26376_12_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_12_gram37_run0 0 0 3 11 (-36285925036048) true).map Grid.toRows)
private def box26376_12_gram37_right : Option (Grid 12) := box26376_12_gram37_rightRows.map Grid.ofRows
private theorem box26376_12_gram37_right_eq : splitChild? row26376Orientation.signs box26376_12_gram37_run0 0 0 3 11 (-36285925036048) true = box26376_12_gram37_right := by decide +kernel

private def box26376_12_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_12_gram37_left.bind (run row26376Orientation.signs 32 0x321021a8a29782b632b692b3b293b26132902180321092a7a9b1a2618261a6212180a297a1b5a9b192b1ba81a681b261826121b086b381438043b26121b082b663b490b484b391b3b95363b153b1b431b031))).map Grid.toRows)
private def box26376_12_gram38_run0 : Option (Grid 12) := box26376_12_gram38_run0Rows.map Grid.ofRows
private theorem box26376_12_gram38_run0_eq : (box26376_12_gram37_left.bind (run row26376Orientation.signs 32 0x321021a8a29782b632b692b3b293b26132902180321092a7a9b1a2618261a6212180a297a1b5a9b192b1ba81a681b261826121b086b381438043b26121b082b663b490b484b391b3b95363b153b1b431b031)) = box26376_12_gram38_run0 := by decide +kernel

private def box26376_12_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_12_gram38_run0.bind (run row26376Orientation.signs 9 0x321021a8a29782b632b692b3b293b2613290))).map Grid.toRows)
private def box26376_12_gram38_run32 : Option (Grid 12) := box26376_12_gram38_run32Rows.map Grid.ofRows
private theorem box26376_12_gram38_run32_eq : (box26376_12_gram38_run0.bind (run row26376Orientation.signs 9 0x321021a8a29782b632b692b3b293b2613290)) = box26376_12_gram38_run32 := by decide +kernel

private theorem box26376_12_gram38_run : box26376_12_gram37_left.bind (run row26376Orientation.signs 41 0x321021a8a29782b632b692b3b293b26132902180321092a7a9b1a2618261a6212180a297a1b5a9b192b1ba81a681b261826121b086b381438043b26121b082b663b490b484b391b3b95363b153b1b431b031) = box26376_12_gram38_run32 :=
  run_from_eq row26376Orientation.signs 32 9 0x321021a8a29782b632b692b3b293b26132902180321092a7a9b1a2618261a6212180a297a1b5a9b192b1ba81a681b261826121b086b381438043b26121b082b663b490b484b391b3b95363b153b1b431b031 box26376_12_gram38_run0_eq (box26376_12_gram38_run32_eq)

def box26376_12_gram38 : Tree 12 := .close 41 0x321021a8a29782b632b692b3b293b26132902180321092a7a9b1a2618261a6212180a297a1b5a9b192b1ba81a681b261826121b086b381438043b26121b082b663b490b484b391b3b95363b153b1b431b031
private theorem box26376_12_gram38_checked : box26376_12_gram38.checkToFrom row26376Orientation.signs (fun _ => false) box26376_12_gram37_left = true :=
  Tree.checkToFrom_close_eq box26376_12_gram38_run (by decide +kernel)

private def box26376_12_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_12_gram37_right.bind (run row26376Orientation.signs 32 0x92a7a29782b6a16592b3a9b1ba81a681b261a261a62121b03210a297a16592b3a9b1ba81a681b261a621a297a16592b3a9b186a1ba81a681a62121b03210a297a16592b3a9b186a1ba81a681b261a62121b03210a297a16592b3a9b186a1ba81a681b261a62121b03210a297a16592b3a9b186a1ba81a681b261a62121b03210a297a16592b3b261a62121b03210a29792b3b26121b03210b26121b0a9b1ba81a681b26121b086b365b391b3b9538143b26121b0b21093b463b485b384b353b1b431b031))).map Grid.toRows)
private def box26376_12_gram39_run0 : Option (Grid 12) := box26376_12_gram39_run0Rows.map Grid.ofRows
private theorem box26376_12_gram39_run0_eq : (box26376_12_gram37_right.bind (run row26376Orientation.signs 32 0x92a7a29782b6a16592b3a9b1ba81a681b261a261a62121b03210a297a16592b3a9b1ba81a681b261a621a297a16592b3a9b186a1ba81a681a62121b03210a297a16592b3a9b186a1ba81a681b261a62121b03210a297a16592b3a9b186a1ba81a681b261a62121b03210a297a16592b3a9b186a1ba81a681b261a62121b03210a297a16592b3b261a62121b03210a29792b3b26121b03210b26121b0a9b1ba81a681b26121b086b365b391b3b9538143b26121b0b21093b463b485b384b353b1b431b031)) = box26376_12_gram39_run0 := by decide +kernel

private def box26376_12_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_12_gram39_run0.bind (run row26376Orientation.signs 32 0x92a7a29782b6a16592b3a9b1ba81a681b261a261a62121b03210a297a16592b3a9b1ba81a681b261a621a297a16592b3a9b186a1ba81a681a62121b03210a297a16592b3a9b186a1ba81a681b261a62121b03210a297a16592b3a9b186a1ba81a681b261a62121b03210a297a16592b3a9b186a1ba81a681b261a62121b03210a297a165))).map Grid.toRows)
private def box26376_12_gram39_run32 : Option (Grid 12) := box26376_12_gram39_run32Rows.map Grid.ofRows
private theorem box26376_12_gram39_run32_eq : (box26376_12_gram39_run0.bind (run row26376Orientation.signs 32 0x92a7a29782b6a16592b3a9b1ba81a681b261a261a62121b03210a297a16592b3a9b1ba81a681b261a621a297a16592b3a9b186a1ba81a681a62121b03210a297a16592b3a9b186a1ba81a681b261a62121b03210a297a16592b3a9b186a1ba81a681b261a62121b03210a297a16592b3a9b186a1ba81a681b261a62121b03210a297a165)) = box26376_12_gram39_run32 := by decide +kernel

private def box26376_12_gram39_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_12_gram39_run32.bind (run row26376Orientation.signs 32 0x92a7a29782b6a16592b3a9b1ba81a681b261a261a62121b03210a297a16592b3a9b1ba81a681b261a621a297a16592b3a9b186a1ba81a681a62121b03210a297a16592b3))).map Grid.toRows)
private def box26376_12_gram39_run64 : Option (Grid 12) := box26376_12_gram39_run64Rows.map Grid.ofRows
private theorem box26376_12_gram39_run64_eq : (box26376_12_gram39_run32.bind (run row26376Orientation.signs 32 0x92a7a29782b6a16592b3a9b1ba81a681b261a261a62121b03210a297a16592b3a9b1ba81a681b261a621a297a16592b3a9b186a1ba81a681a62121b03210a297a16592b3)) = box26376_12_gram39_run64 := by decide +kernel

private def box26376_12_gram39_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_12_gram39_run64.bind (run row26376Orientation.signs 2 0x92a7a297))).map Grid.toRows)
private def box26376_12_gram39_run96 : Option (Grid 12) := box26376_12_gram39_run96Rows.map Grid.ofRows
private theorem box26376_12_gram39_run96_eq : (box26376_12_gram39_run64.bind (run row26376Orientation.signs 2 0x92a7a297)) = box26376_12_gram39_run96 := by decide +kernel

private theorem box26376_12_gram39_run : box26376_12_gram37_right.bind (run row26376Orientation.signs 98 0x92a7a29782b6a16592b3a9b1ba81a681b261a261a62121b03210a297a16592b3a9b1ba81a681b261a621a297a16592b3a9b186a1ba81a681a62121b03210a297a16592b3a9b186a1ba81a681b261a62121b03210a297a16592b3a9b186a1ba81a681b261a62121b03210a297a16592b3a9b186a1ba81a681b261a62121b03210a297a16592b3b261a62121b03210a29792b3b26121b03210b26121b0a9b1ba81a681b26121b086b365b391b3b9538143b26121b0b21093b463b485b384b353b1b431b031) = box26376_12_gram39_run96 :=
  run_from_eq row26376Orientation.signs 32 66 0x92a7a29782b6a16592b3a9b1ba81a681b261a261a62121b03210a297a16592b3a9b1ba81a681b261a621a297a16592b3a9b186a1ba81a681a62121b03210a297a16592b3a9b186a1ba81a681b261a62121b03210a297a16592b3a9b186a1ba81a681b261a62121b03210a297a16592b3a9b186a1ba81a681b261a62121b03210a297a16592b3b261a62121b03210a29792b3b26121b03210b26121b0a9b1ba81a681b26121b086b365b391b3b9538143b26121b0b21093b463b485b384b353b1b431b031 box26376_12_gram39_run0_eq (run_from_eq row26376Orientation.signs 32 34 0x92a7a29782b6a16592b3a9b1ba81a681b261a261a62121b03210a297a16592b3a9b1ba81a681b261a621a297a16592b3a9b186a1ba81a681a62121b03210a297a16592b3a9b186a1ba81a681b261a62121b03210a297a16592b3a9b186a1ba81a681b261a62121b03210a297a16592b3a9b186a1ba81a681b261a62121b03210a297a165 box26376_12_gram39_run32_eq (run_from_eq row26376Orientation.signs 32 2 0x92a7a29782b6a16592b3a9b1ba81a681b261a261a62121b03210a297a16592b3a9b1ba81a681b261a621a297a16592b3a9b186a1ba81a681a62121b03210a297a16592b3 box26376_12_gram39_run64_eq (box26376_12_gram39_run96_eq)))

private def box26376_12_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_12_gram39_run96 0 0 1 11 (106150974058947) false).map Grid.toRows)
private def box26376_12_gram39_left : Option (Grid 12) := box26376_12_gram39_leftRows.map Grid.ofRows
private theorem box26376_12_gram39_left_eq : splitChild? row26376Orientation.signs box26376_12_gram39_run96 0 0 1 11 (106150974058947) false = box26376_12_gram39_left := by decide +kernel

private def box26376_12_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_12_gram39_run96 0 0 1 11 (106150974058947) true).map Grid.toRows)
private def box26376_12_gram39_right : Option (Grid 12) := box26376_12_gram39_rightRows.map Grid.ofRows
private theorem box26376_12_gram39_right_eq : splitChild? row26376Orientation.signs box26376_12_gram39_run96 0 0 1 11 (106150974058947) true = box26376_12_gram39_right := by decide +kernel

private def box26376_12_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_12_gram39_left.bind (run row26376Orientation.signs 28 0x5420541052a8a29782b642b686a565b392b35493b953a9b1a6b186b185b153b150b1b2a182a1ba81ba61b2615261b431b031a62121b0b210))).map Grid.toRows)
private def box26376_12_gram40_run0 : Option (Grid 12) := box26376_12_gram40_run0Rows.map Grid.ofRows
private theorem box26376_12_gram40_run0_eq : (box26376_12_gram39_left.bind (run row26376Orientation.signs 28 0x5420541052a8a29782b642b686a565b392b35493b953a9b1a6b186b185b153b150b1b2a182a1ba81ba61b2615261b431b031a62121b0b210)) = box26376_12_gram40_run0 := by decide +kernel

private theorem box26376_12_gram40_run : box26376_12_gram39_left.bind (run row26376Orientation.signs 28 0x5420541052a8a29782b642b686a565b392b35493b953a9b1a6b186b185b153b150b1b2a182a1ba81ba61b2615261b431b031a62121b0b210) = box26376_12_gram40_run0 :=
  box26376_12_gram40_run0_eq

def box26376_12_gram40 : Tree 12 := .close 28 0x5420541052a8a29782b642b686a565b392b35493b953a9b1a6b186b185b153b150b1b2a182a1ba81ba61b2615261b431b031a62121b0b210
private theorem box26376_12_gram40_checked : box26376_12_gram40.checkToFrom row26376Orientation.signs (fun _ => false) box26376_12_gram39_left = true :=
  Tree.checkToFrom_close_eq box26376_12_gram40_run (by decide +kernel)

private def box26376_12_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_12_gram39_right.bind (run row26376Orientation.signs 25 0xb06460a2a062a681a081a2616031a29761b5a165a06563b460b465b392b380b3b953a9b163b153b150b1b431b031a6216021))).map Grid.toRows)
private def box26376_12_gram41_run0 : Option (Grid 12) := box26376_12_gram41_run0Rows.map Grid.ofRows
private theorem box26376_12_gram41_run0_eq : (box26376_12_gram39_right.bind (run row26376Orientation.signs 25 0xb06460a2a062a681a081a2616031a29761b5a165a06563b460b465b392b380b3b953a9b163b153b150b1b431b031a6216021)) = box26376_12_gram41_run0 := by decide +kernel

private theorem box26376_12_gram41_run : box26376_12_gram39_right.bind (run row26376Orientation.signs 25 0xb06460a2a062a681a081a2616031a29761b5a165a06563b460b465b392b380b3b953a9b163b153b150b1b431b031a6216021) = box26376_12_gram41_run0 :=
  box26376_12_gram41_run0_eq

def box26376_12_gram41 : Tree 12 := .close 25 0xb06460a2a062a681a081a2616031a29761b5a165a06563b460b465b392b380b3b953a9b163b153b150b1b431b031a6216021
private theorem box26376_12_gram41_checked : box26376_12_gram41.checkToFrom row26376Orientation.signs (fun _ => false) box26376_12_gram39_right = true :=
  Tree.checkToFrom_close_eq box26376_12_gram41_run (by decide +kernel)

def box26376_12_gram39 : Tree 12 := .split 98 0x92a7a29782b6a16592b3a9b1ba81a681b261a261a62121b03210a297a16592b3a9b1ba81a681b261a621a297a16592b3a9b186a1ba81a681a62121b03210a297a16592b3a9b186a1ba81a681b261a62121b03210a297a16592b3a9b186a1ba81a681b261a62121b03210a297a16592b3a9b186a1ba81a681b261a62121b03210a297a16592b3b261a62121b03210a29792b3b26121b03210b26121b0a9b1ba81a681b26121b086b365b391b3b9538143b26121b0b21093b463b485b384b353b1b431b031 1 11 (106150974058947) box26376_12_gram40 box26376_12_gram41
private theorem box26376_12_gram39_checked : box26376_12_gram39.checkToFrom row26376Orientation.signs (fun _ => false) box26376_12_gram37_right = true :=
  Tree.checkToFrom_split_eq box26376_12_gram39_run box26376_12_gram39_left_eq box26376_12_gram39_right_eq box26376_12_gram40_checked box26376_12_gram41_checked

def box26376_12_gram37 : Tree 12 := .split 3 0xa6b861b586b1 3 11 (-36285925036048) box26376_12_gram38 box26376_12_gram39
private theorem box26376_12_gram37_checked : box26376_12_gram37.checkToFrom row26376Orientation.signs (fun _ => false) box26376_12_gram35_right = true :=
  Tree.checkToFrom_split_eq box26376_12_gram37_run box26376_12_gram37_left_eq box26376_12_gram37_right_eq box26376_12_gram38_checked box26376_12_gram39_checked

def box26376_12_gram35 : Tree 12 := .split 2 0xa0b5b031 1 11 (99801937108143) box26376_12_gram36 box26376_12_gram37
private theorem box26376_12_gram35_checked : box26376_12_gram35.checkToFrom row26376Orientation.signs (fun _ => false) box26376_12_gram25_right = true :=
  Tree.checkToFrom_split_eq box26376_12_gram35_run box26376_12_gram35_left_eq box26376_12_gram35_right_eq box26376_12_gram36_checked box26376_12_gram37_checked

def box26376_12_gram25 : Tree 12 := .split 0 0x0 3 11 (-45983688587637) box26376_12_gram26 box26376_12_gram35
theorem box26376_12_gram25_checked : box26376_12_gram25.checkToFrom row26376Orientation.signs (fun _ => false) box26376_12_gram24_left = true :=
  Tree.checkToFrom_split_eq box26376_12_gram25_run box26376_12_gram25_left_eq box26376_12_gram25_right_eq box26376_12_gram26_checked box26376_12_gram35_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
