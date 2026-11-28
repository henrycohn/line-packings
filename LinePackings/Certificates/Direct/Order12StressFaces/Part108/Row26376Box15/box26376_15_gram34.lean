module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26376Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26376Box15.Bounds

/-! # Gram checks for row 26376 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box26376_15_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_15_gram33_left.bind (run row26376Orientation.signs 4 0xa0b563b150b1b031))).map Grid.toRows)
private def box26376_15_gram34_run0 : Option (Grid 12) := box26376_15_gram34_run0Rows.map Grid.ofRows
private theorem box26376_15_gram34_run0_eq : (box26376_15_gram33_left.bind (run row26376Orientation.signs 4 0xa0b563b150b1b031)) = box26376_15_gram34_run0 := by decide +kernel

private theorem box26376_15_gram34_run : box26376_15_gram33_left.bind (run row26376Orientation.signs 4 0xa0b563b150b1b031) = box26376_15_gram34_run0 :=
  box26376_15_gram34_run0_eq

private def box26376_15_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_15_gram34_run0 0 0 1 11 (100704258570477) false).map Grid.toRows)
private def box26376_15_gram34_left : Option (Grid 12) := box26376_15_gram34_leftRows.map Grid.ofRows
private theorem box26376_15_gram34_left_eq : splitChild? row26376Orientation.signs box26376_15_gram34_run0 0 0 1 11 (100704258570477) false = box26376_15_gram34_left := by decide +kernel

private def box26376_15_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_15_gram34_run0 0 0 1 11 (100704258570477) true).map Grid.toRows)
private def box26376_15_gram34_right : Option (Grid 12) := box26376_15_gram34_rightRows.map Grid.ofRows
private theorem box26376_15_gram34_right_eq : splitChild? row26376Orientation.signs box26376_15_gram34_run0 0 0 1 11 (100704258570477) true = box26376_15_gram34_right := by decide +kernel

private def box26376_15_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_15_gram34_left.bind (run row26376Orientation.signs 11 0xa395a9b1ba81904184b391b381b380b353b1b431b031))).map Grid.toRows)
private def box26376_15_gram35_run0 : Option (Grid 12) := box26376_15_gram35_run0Rows.map Grid.ofRows
private theorem box26376_15_gram35_run0_eq : (box26376_15_gram34_left.bind (run row26376Orientation.signs 11 0xa395a9b1ba81904184b391b381b380b353b1b431b031)) = box26376_15_gram35_run0 := by decide +kernel

private theorem box26376_15_gram35_run : box26376_15_gram34_left.bind (run row26376Orientation.signs 11 0xa395a9b1ba81904184b391b381b380b353b1b431b031) = box26376_15_gram35_run0 :=
  box26376_15_gram35_run0_eq

private def box26376_15_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_15_gram35_run0 0 0 3 11 (-57814770123587) false).map Grid.toRows)
private def box26376_15_gram35_left : Option (Grid 12) := box26376_15_gram35_leftRows.map Grid.ofRows
private theorem box26376_15_gram35_left_eq : splitChild? row26376Orientation.signs box26376_15_gram35_run0 0 0 3 11 (-57814770123587) false = box26376_15_gram35_left := by decide +kernel

private def box26376_15_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_15_gram35_run0 0 0 3 11 (-57814770123587) true).map Grid.toRows)
private def box26376_15_gram35_right : Option (Grid 12) := box26376_15_gram35_rightRows.map Grid.ofRows
private theorem box26376_15_gram35_right_eq : splitChild? row26376Orientation.signs box26376_15_gram35_run0 0 0 3 11 (-57814770123587) true = box26376_15_gram35_right := by decide +kernel

private def box26376_15_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_15_gram35_left.bind (run row26376Orientation.signs 32 0x706276a1a67171807620719870986194609496b36072706287a176a1904171807098b9a591a56094706287a176a19041603187b971b9b7a9a9b893b8b798a1b5b9a591a571a5b795619498b3a6b396b3ba8375a9a9b8a6b8a3b893b8a1b5b9a598a598b385b3ba83ba53a953a653804398b1984085baa3b8b9a598a5a39563b484b381b3ba83ba53854354b163b153b1b431))).map Grid.toRows)
private def box26376_15_gram36_run0 : Option (Grid 12) := box26376_15_gram36_run0Rows.map Grid.ofRows
private theorem box26376_15_gram36_run0_eq : (box26376_15_gram35_left.bind (run row26376Orientation.signs 32 0x706276a1a67171807620719870986194609496b36072706287a176a1904171807098b9a591a56094706287a176a19041603187b971b9b7a9a9b893b8b798a1b5b9a591a571a5b795619498b3a6b396b3ba8375a9a9b8a6b8a3b893b8a1b5b9a598a598b385b3ba83ba53a953a653804398b1984085baa3b8b9a598a5a39563b484b381b3ba83ba53854354b163b153b1b431)) = box26376_15_gram36_run0 := by decide +kernel

private def box26376_15_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_15_gram36_run0.bind (run row26376Orientation.signs 32 0x706276a1a67171807620719870986194609496b36072706287a176a1904171807098b9a591a56094706287a176a19041603187b971b9b7a9a9b893b8b798a1b5b9a591a571a5b795619498b3a6b396b3ba83))).map Grid.toRows)
private def box26376_15_gram36_run32 : Option (Grid 12) := box26376_15_gram36_run32Rows.map Grid.ofRows
private theorem box26376_15_gram36_run32_eq : (box26376_15_gram36_run0.bind (run row26376Orientation.signs 32 0x706276a1a67171807620719870986194609496b36072706287a176a1904171807098b9a591a56094706287a176a19041603187b971b9b7a9a9b893b8b798a1b5b9a591a571a5b795619498b3a6b396b3ba83)) = box26376_15_gram36_run32 := by decide +kernel

private def box26376_15_gram36_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_15_gram36_run32.bind (run row26376Orientation.signs 9 0x706276a1a671718076207198709861946094))).map Grid.toRows)
private def box26376_15_gram36_run64 : Option (Grid 12) := box26376_15_gram36_run64Rows.map Grid.ofRows
private theorem box26376_15_gram36_run64_eq : (box26376_15_gram36_run32.bind (run row26376Orientation.signs 9 0x706276a1a671718076207198709861946094)) = box26376_15_gram36_run64 := by decide +kernel

private theorem box26376_15_gram36_run : box26376_15_gram35_left.bind (run row26376Orientation.signs 73 0x706276a1a67171807620719870986194609496b36072706287a176a1904171807098b9a591a56094706287a176a19041603187b971b9b7a9a9b893b8b798a1b5b9a591a571a5b795619498b3a6b396b3ba8375a9a9b8a6b8a3b893b8a1b5b9a598a598b385b3ba83ba53a953a653804398b1984085baa3b8b9a598a5a39563b484b381b3ba83ba53854354b163b153b1b431) = box26376_15_gram36_run64 :=
  run_from_eq row26376Orientation.signs 32 41 0x706276a1a67171807620719870986194609496b36072706287a176a1904171807098b9a591a56094706287a176a19041603187b971b9b7a9a9b893b8b798a1b5b9a591a571a5b795619498b3a6b396b3ba8375a9a9b8a6b8a3b893b8a1b5b9a598a598b385b3ba83ba53a953a653804398b1984085baa3b8b9a598a5a39563b484b381b3ba83ba53854354b163b153b1b431 box26376_15_gram36_run0_eq (run_from_eq row26376Orientation.signs 32 9 0x706276a1a67171807620719870986194609496b36072706287a176a1904171807098b9a591a56094706287a176a19041603187b971b9b7a9a9b893b8b798a1b5b9a591a571a5b795619498b3a6b396b3ba83 box26376_15_gram36_run32_eq (box26376_15_gram36_run64_eq))

def box26376_15_gram36 : Tree 12 := .close 73 0x706276a1a67171807620719870986194609496b36072706287a176a1904171807098b9a591a56094706287a176a19041603187b971b9b7a9a9b893b8b798a1b5b9a591a571a5b795619498b3a6b396b3ba8375a9a9b8a6b8a3b893b8a1b5b9a598a598b385b3ba83ba53a953a653804398b1984085baa3b8b9a598a5a39563b484b381b3ba83ba53854354b163b153b1b431
private theorem box26376_15_gram36_checked : box26376_15_gram36.checkToFrom row26376Orientation.signs (fun _ => false) box26376_15_gram35_left = true :=
  Tree.checkToFrom_close_eq box26376_15_gram36_run (by decide +kernel)

private def box26376_15_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_15_gram35_right.bind (run row26376Orientation.signs 32 0x908398a290a2a092a972a062804292b1b2a182a1a681a281b26182614231329021409230213092a7a29742b632b6b2a1a28182616031a6219280428021303210a9b8a29732b6b9a5619496b3b2a182a18261904192802180a9b8a297b9a591a5619498b396b3a0b1826192802180a9b892a7a297a1b5b9a5ba818261a9b8a6b892a782b698a5619498b396b386b385b3ba53b9538143804398b186b185b121b0984098a5a39593b463b490b484b3b953854354b153b1b431b031))).map Grid.toRows)
private def box26376_15_gram37_run0 : Option (Grid 12) := box26376_15_gram37_run0Rows.map Grid.ofRows
private theorem box26376_15_gram37_run0_eq : (box26376_15_gram35_right.bind (run row26376Orientation.signs 32 0x908398a290a2a092a972a062804292b1b2a182a1a681a281b26182614231329021409230213092a7a29742b632b6b2a1a28182616031a6219280428021303210a9b8a29732b6b9a5619496b3b2a182a18261904192802180a9b8a297b9a591a5619498b396b3a0b1826192802180a9b892a7a297a1b5b9a5ba818261a9b8a6b892a782b698a5619498b396b386b385b3ba53b9538143804398b186b185b121b0984098a5a39593b463b490b484b3b953854354b153b1b431b031)) = box26376_15_gram37_run0 := by decide +kernel

private def box26376_15_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_15_gram37_run0.bind (run row26376Orientation.signs 32 0x908398a290a2a092a972a062804292b1b2a182a1a681a281b26182614231329021409230213092a7a29742b632b6b2a1a28182616031a6219280428021303210a9b8a29732b6b9a5619496b3b2a182a18261904192802180a9b8a297b9a591a5619498b396b3a0b1826192802180a9b892a7a297a1b5b9a5ba81))).map Grid.toRows)
private def box26376_15_gram37_run32 : Option (Grid 12) := box26376_15_gram37_run32Rows.map Grid.ofRows
private theorem box26376_15_gram37_run32_eq : (box26376_15_gram37_run0.bind (run row26376Orientation.signs 32 0x908398a290a2a092a972a062804292b1b2a182a1a681a281b26182614231329021409230213092a7a29742b632b6b2a1a28182616031a6219280428021303210a9b8a29732b6b9a5619496b3b2a182a18261904192802180a9b8a297b9a591a5619498b396b3a0b1826192802180a9b892a7a297a1b5b9a5ba81)) = box26376_15_gram37_run32 := by decide +kernel

private def box26376_15_gram37_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_15_gram37_run32.bind (run row26376Orientation.signs 29 0x908398a290a2a092a972a062804292b1b2a182a1a681a281b26182614231329021409230213092a7a29742b632b6b2a1a28182616031a6219280))).map Grid.toRows)
private def box26376_15_gram37_run64 : Option (Grid 12) := box26376_15_gram37_run64Rows.map Grid.ofRows
private theorem box26376_15_gram37_run64_eq : (box26376_15_gram37_run32.bind (run row26376Orientation.signs 29 0x908398a290a2a092a972a062804292b1b2a182a1a681a281b26182614231329021409230213092a7a29742b632b6b2a1a28182616031a6219280)) = box26376_15_gram37_run64 := by decide +kernel

private theorem box26376_15_gram37_run : box26376_15_gram35_right.bind (run row26376Orientation.signs 93 0x908398a290a2a092a972a062804292b1b2a182a1a681a281b26182614231329021409230213092a7a29742b632b6b2a1a28182616031a6219280428021303210a9b8a29732b6b9a5619496b3b2a182a18261904192802180a9b8a297b9a591a5619498b396b3a0b1826192802180a9b892a7a297a1b5b9a5ba818261a9b8a6b892a782b698a5619498b396b386b385b3ba53b9538143804398b186b185b121b0984098a5a39593b463b490b484b3b953854354b153b1b431b031) = box26376_15_gram37_run64 :=
  run_from_eq row26376Orientation.signs 32 61 0x908398a290a2a092a972a062804292b1b2a182a1a681a281b26182614231329021409230213092a7a29742b632b6b2a1a28182616031a6219280428021303210a9b8a29732b6b9a5619496b3b2a182a18261904192802180a9b8a297b9a591a5619498b396b3a0b1826192802180a9b892a7a297a1b5b9a5ba818261a9b8a6b892a782b698a5619498b396b386b385b3ba53b9538143804398b186b185b121b0984098a5a39593b463b490b484b3b953854354b153b1b431b031 box26376_15_gram37_run0_eq (run_from_eq row26376Orientation.signs 32 29 0x908398a290a2a092a972a062804292b1b2a182a1a681a281b26182614231329021409230213092a7a29742b632b6b2a1a28182616031a6219280428021303210a9b8a29732b6b9a5619496b3b2a182a18261904192802180a9b8a297b9a591a5619498b396b3a0b1826192802180a9b892a7a297a1b5b9a5ba81 box26376_15_gram37_run32_eq (box26376_15_gram37_run64_eq))

def box26376_15_gram37 : Tree 12 := .close 93 0x908398a290a2a092a972a062804292b1b2a182a1a681a281b26182614231329021409230213092a7a29742b632b6b2a1a28182616031a6219280428021303210a9b8a29732b6b9a5619496b3b2a182a18261904192802180a9b8a297b9a591a5619498b396b3a0b1826192802180a9b892a7a297a1b5b9a5ba818261a9b8a6b892a782b698a5619498b396b386b385b3ba53b9538143804398b186b185b121b0984098a5a39593b463b490b484b3b953854354b153b1b431b031
private theorem box26376_15_gram37_checked : box26376_15_gram37.checkToFrom row26376Orientation.signs (fun _ => false) box26376_15_gram35_right = true :=
  Tree.checkToFrom_close_eq box26376_15_gram37_run (by decide +kernel)

def box26376_15_gram35 : Tree 12 := .split 11 0xa395a9b1ba81904184b391b381b380b353b1b431b031 3 11 (-57814770123587) box26376_15_gram36 box26376_15_gram37
private theorem box26376_15_gram35_checked : box26376_15_gram35.checkToFrom row26376Orientation.signs (fun _ => false) box26376_15_gram34_left = true :=
  Tree.checkToFrom_split_eq box26376_15_gram35_run box26376_15_gram35_left_eq box26376_15_gram35_right_eq box26376_15_gram36_checked box26376_15_gram37_checked

private def box26376_15_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_15_gram34_right.bind (run row26376Orientation.signs 14 0xa395a9b1ba83a395a9b1ba818143a3b861b584b391b353b1ba81b431))).map Grid.toRows)
private def box26376_15_gram38_run0 : Option (Grid 12) := box26376_15_gram38_run0Rows.map Grid.ofRows
private theorem box26376_15_gram38_run0_eq : (box26376_15_gram34_right.bind (run row26376Orientation.signs 14 0xa395a9b1ba83a395a9b1ba818143a3b861b584b391b353b1ba81b431)) = box26376_15_gram38_run0 := by decide +kernel

private theorem box26376_15_gram38_run : box26376_15_gram34_right.bind (run row26376Orientation.signs 14 0xa395a9b1ba83a395a9b1ba818143a3b861b584b391b353b1ba81b431) = box26376_15_gram38_run0 :=
  box26376_15_gram38_run0_eq

private def box26376_15_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_15_gram38_run0 0 0 3 11 (-57814770123587) false).map Grid.toRows)
private def box26376_15_gram38_left : Option (Grid 12) := box26376_15_gram38_leftRows.map Grid.ofRows
private theorem box26376_15_gram38_left_eq : splitChild? row26376Orientation.signs box26376_15_gram38_run0 0 0 3 11 (-57814770123587) false = box26376_15_gram38_left := by decide +kernel

private def box26376_15_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_15_gram38_run0 0 0 3 11 (-57814770123587) true).map Grid.toRows)
private def box26376_15_gram38_right : Option (Grid 12) := box26376_15_gram38_rightRows.map Grid.ofRows
private theorem box26376_15_gram38_right_eq : splitChild? row26376Orientation.signs box26376_15_gram38_run0 0 0 3 11 (-57814770123587) true = box26376_15_gram38_right := by decide +kernel

private def box26376_15_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_15_gram38_left.bind (run row26376Orientation.signs 32 0xb9a571a598b3ba83ba539043904187b9b7a975a9a9b8b9a5b795a39598b3914375a9a9b8a3b893b8b9a598a5a9b398b385b3ba83ba53804398b185b1984185baa3b8a395a9b398b384b381b3ba83ba5353b1))).map Grid.toRows)
private def box26376_15_gram39_run0 : Option (Grid 12) := box26376_15_gram39_run0Rows.map Grid.ofRows
private theorem box26376_15_gram39_run0_eq : (box26376_15_gram38_left.bind (run row26376Orientation.signs 32 0xb9a571a598b3ba83ba539043904187b9b7a975a9a9b8b9a5b795a39598b3914375a9a9b8a3b893b8b9a598a5a9b398b385b3ba83ba53804398b185b1984185baa3b8a395a9b398b384b381b3ba83ba5353b1)) = box26376_15_gram39_run0 := by decide +kernel

private def box26376_15_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_15_gram39_run0.bind (run row26376Orientation.signs 9 0xb9a571a598b3ba83ba539043904187b9b7a9))).map Grid.toRows)
private def box26376_15_gram39_run32 : Option (Grid 12) := box26376_15_gram39_run32Rows.map Grid.ofRows
private theorem box26376_15_gram39_run32_eq : (box26376_15_gram39_run0.bind (run row26376Orientation.signs 9 0xb9a571a598b3ba83ba539043904187b9b7a9)) = box26376_15_gram39_run32 := by decide +kernel

private theorem box26376_15_gram39_run : box26376_15_gram38_left.bind (run row26376Orientation.signs 41 0xb9a571a598b3ba83ba539043904187b9b7a975a9a9b8b9a5b795a39598b3914375a9a9b8a3b893b8b9a598a5a9b398b385b3ba83ba53804398b185b1984185baa3b8a395a9b398b384b381b3ba83ba5353b1) = box26376_15_gram39_run32 :=
  run_from_eq row26376Orientation.signs 32 9 0xb9a571a598b3ba83ba539043904187b9b7a975a9a9b8b9a5b795a39598b3914375a9a9b8a3b893b8b9a598a5a9b398b385b3ba83ba53804398b185b1984185baa3b8a395a9b398b384b381b3ba83ba5353b1 box26376_15_gram39_run0_eq (box26376_15_gram39_run32_eq)

private def box26376_15_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_15_gram39_run32 0 0 1 11 (106754391668768) false).map Grid.toRows)
private def box26376_15_gram39_left : Option (Grid 12) := box26376_15_gram39_leftRows.map Grid.ofRows
private theorem box26376_15_gram39_left_eq : splitChild? row26376Orientation.signs box26376_15_gram39_run32 0 0 1 11 (106754391668768) false = box26376_15_gram39_left := by decide +kernel

private def box26376_15_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_15_gram39_run32 0 0 1 11 (106754391668768) true).map Grid.toRows)
private def box26376_15_gram39_right : Option (Grid 12) := box26376_15_gram39_rightRows.map Grid.ofRows
private theorem box26376_15_gram39_right_eq : splitChild? row26376Orientation.signs box26376_15_gram39_run32 0 0 1 11 (106754391668768) true = box26376_15_gram39_right := by decide +kernel

private def box26376_15_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_15_gram39_left.bind (run row26376Orientation.signs 32 0xa620a297a097609496b390436072706276a1a261a04192b0a4b9a9b8a6b893b87198709892a7a297a1b5b9a598a591a5609498b396b386b3ba83ba539043804386b185b187a192b071b021b087b9b7a993b8b79871987098a1b5b9a598a5a39563b485b3a4b384b381b3a953905363b153b150b1b431b031))).map Grid.toRows)
private def box26376_15_gram40_run0 : Option (Grid 12) := box26376_15_gram40_run0Rows.map Grid.ofRows
private theorem box26376_15_gram40_run0_eq : (box26376_15_gram39_left.bind (run row26376Orientation.signs 32 0xa620a297a097609496b390436072706276a1a261a04192b0a4b9a9b8a6b893b87198709892a7a297a1b5b9a598a591a5609498b396b386b3ba83ba539043804386b185b187a192b071b021b087b9b7a993b8b79871987098a1b5b9a598a5a39563b485b3a4b384b381b3a953905363b153b150b1b431b031)) = box26376_15_gram40_run0 := by decide +kernel

private def box26376_15_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_15_gram40_run0.bind (run row26376Orientation.signs 28 0xa620a297a097609496b390436072706276a1a261a04192b0a4b9a9b8a6b893b87198709892a7a297a1b5b9a598a591a5609498b396b386b3))).map Grid.toRows)
private def box26376_15_gram40_run32 : Option (Grid 12) := box26376_15_gram40_run32Rows.map Grid.ofRows
private theorem box26376_15_gram40_run32_eq : (box26376_15_gram40_run0.bind (run row26376Orientation.signs 28 0xa620a297a097609496b390436072706276a1a261a04192b0a4b9a9b8a6b893b87198709892a7a297a1b5b9a598a591a5609498b396b386b3)) = box26376_15_gram40_run32 := by decide +kernel

private theorem box26376_15_gram40_run : box26376_15_gram39_left.bind (run row26376Orientation.signs 60 0xa620a297a097609496b390436072706276a1a261a04192b0a4b9a9b8a6b893b87198709892a7a297a1b5b9a598a591a5609498b396b386b3ba83ba539043804386b185b187a192b071b021b087b9b7a993b8b79871987098a1b5b9a598a5a39563b485b3a4b384b381b3a953905363b153b150b1b431b031) = box26376_15_gram40_run32 :=
  run_from_eq row26376Orientation.signs 32 28 0xa620a297a097609496b390436072706276a1a261a04192b0a4b9a9b8a6b893b87198709892a7a297a1b5b9a598a591a5609498b396b386b3ba83ba539043804386b185b187a192b071b021b087b9b7a993b8b79871987098a1b5b9a598a5a39563b485b3a4b384b381b3a953905363b153b150b1b431b031 box26376_15_gram40_run0_eq (box26376_15_gram40_run32_eq)

def box26376_15_gram40 : Tree 12 := .close 60 0xa620a297a097609496b390436072706276a1a261a04192b0a4b9a9b8a6b893b87198709892a7a297a1b5b9a598a591a5609498b396b386b3ba83ba539043804386b185b187a192b071b021b087b9b7a993b8b79871987098a1b5b9a598a5a39563b485b3a4b384b381b3a953905363b153b150b1b431b031
private theorem box26376_15_gram40_checked : box26376_15_gram40.checkToFrom row26376Orientation.signs (fun _ => false) box26376_15_gram39_left = true :=
  Tree.checkToFrom_close_eq box26376_15_gram40_run (by decide +kernel)

private def box26376_15_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_15_gram39_right.bind (run row26376Orientation.signs 32 0x906496b3b9a3ba8390436072706276a193baa6b8a3b8b3a871987098a1b58093ba83ba53a653905391439043804386b160b187a171b087b9b7a9a9b893b8b79871987098a1b561b598a5a39593b463b485b384b381b3905385b163b153b150b1b431b031))).map Grid.toRows)
private def box26376_15_gram41_run0 : Option (Grid 12) := box26376_15_gram41_run0Rows.map Grid.ofRows
private theorem box26376_15_gram41_run0_eq : (box26376_15_gram39_right.bind (run row26376Orientation.signs 32 0x906496b3b9a3ba8390436072706276a193baa6b8a3b8b3a871987098a1b58093ba83ba53a653905391439043804386b160b187a171b087b9b7a9a9b893b8b79871987098a1b561b598a5a39593b463b485b384b381b3905385b163b153b150b1b431b031)) = box26376_15_gram41_run0 := by decide +kernel

private def box26376_15_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_15_gram41_run0.bind (run row26376Orientation.signs 18 0x906496b3b9a3ba8390436072706276a193baa6b8a3b8b3a871987098a1b58093ba83ba53))).map Grid.toRows)
private def box26376_15_gram41_run32 : Option (Grid 12) := box26376_15_gram41_run32Rows.map Grid.ofRows
private theorem box26376_15_gram41_run32_eq : (box26376_15_gram41_run0.bind (run row26376Orientation.signs 18 0x906496b3b9a3ba8390436072706276a193baa6b8a3b8b3a871987098a1b58093ba83ba53)) = box26376_15_gram41_run32 := by decide +kernel

private theorem box26376_15_gram41_run : box26376_15_gram39_right.bind (run row26376Orientation.signs 50 0x906496b3b9a3ba8390436072706276a193baa6b8a3b8b3a871987098a1b58093ba83ba53a653905391439043804386b160b187a171b087b9b7a9a9b893b8b79871987098a1b561b598a5a39593b463b485b384b381b3905385b163b153b150b1b431b031) = box26376_15_gram41_run32 :=
  run_from_eq row26376Orientation.signs 32 18 0x906496b3b9a3ba8390436072706276a193baa6b8a3b8b3a871987098a1b58093ba83ba53a653905391439043804386b160b187a171b087b9b7a9a9b893b8b79871987098a1b561b598a5a39593b463b485b384b381b3905385b163b153b150b1b431b031 box26376_15_gram41_run0_eq (box26376_15_gram41_run32_eq)

def box26376_15_gram41 : Tree 12 := .close 50 0x906496b3b9a3ba8390436072706276a193baa6b8a3b8b3a871987098a1b58093ba83ba53a653905391439043804386b160b187a171b087b9b7a9a9b893b8b79871987098a1b561b598a5a39593b463b485b384b381b3905385b163b153b150b1b431b031
private theorem box26376_15_gram41_checked : box26376_15_gram41.checkToFrom row26376Orientation.signs (fun _ => false) box26376_15_gram39_right = true :=
  Tree.checkToFrom_close_eq box26376_15_gram41_run (by decide +kernel)

def box26376_15_gram39 : Tree 12 := .split 41 0xb9a571a598b3ba83ba539043904187b9b7a975a9a9b8b9a5b795a39598b3914375a9a9b8a3b893b8b9a598a5a9b398b385b3ba83ba53804398b185b1984185baa3b8a395a9b398b384b381b3ba83ba5353b1 1 11 (106754391668768) box26376_15_gram40 box26376_15_gram41
private theorem box26376_15_gram39_checked : box26376_15_gram39.checkToFrom row26376Orientation.signs (fun _ => false) box26376_15_gram38_left = true :=
  Tree.checkToFrom_split_eq box26376_15_gram39_run box26376_15_gram39_left_eq box26376_15_gram39_right_eq box26376_15_gram40_checked box26376_15_gram41_checked

private def box26376_15_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_15_gram38_right.bind (run row26376Orientation.signs 27 0x92a7a297a9b892a798a5a9b398b3ba83ba5398b185b19840a39590b4a9b398b385b384b381b380b3ba83b953854354b153b1b431b031))).map Grid.toRows)
private def box26376_15_gram42_run0 : Option (Grid 12) := box26376_15_gram42_run0Rows.map Grid.ofRows
private theorem box26376_15_gram42_run0_eq : (box26376_15_gram38_right.bind (run row26376Orientation.signs 27 0x92a7a297a9b892a798a5a9b398b3ba83ba5398b185b19840a39590b4a9b398b385b384b381b380b3ba83b953854354b153b1b431b031)) = box26376_15_gram42_run0 := by decide +kernel

private theorem box26376_15_gram42_run : box26376_15_gram38_right.bind (run row26376Orientation.signs 27 0x92a7a297a9b892a798a5a9b398b3ba83ba5398b185b19840a39590b4a9b398b385b384b381b380b3ba83b953854354b153b1b431b031) = box26376_15_gram42_run0 :=
  box26376_15_gram42_run0_eq

private def box26376_15_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_15_gram42_run0 0 0 1 11 (106754391668768) false).map Grid.toRows)
private def box26376_15_gram42_left : Option (Grid 12) := box26376_15_gram42_leftRows.map Grid.ofRows
private theorem box26376_15_gram42_left_eq : splitChild? row26376Orientation.signs box26376_15_gram42_run0 0 0 1 11 (106754391668768) false = box26376_15_gram42_left := by decide +kernel

private def box26376_15_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_15_gram42_run0 0 0 1 11 (106754391668768) true).map Grid.toRows)
private def box26376_15_gram42_right : Option (Grid 12) := box26376_15_gram42_rightRows.map Grid.ofRows
private theorem box26376_15_gram42_right_eq : splitChild? row26376Orientation.signs box26376_15_gram42_run0 0 0 1 11 (106754391668768) true = box26376_15_gram42_right := by decide +kernel

private def box26376_15_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_15_gram42_left.bind (run row26376Orientation.signs 32 0xb06460a2a062a0b1a2818261a62121b082a0a6b8a297a1b586b3ba53804386b192b1a0b182a1ba81b261603121b0a9b898a5a39563b484b391b381b3b95385b163b153b1b431b031))).map Grid.toRows)
private def box26376_15_gram43_run0 : Option (Grid 12) := box26376_15_gram43_run0Rows.map Grid.ofRows
private theorem box26376_15_gram43_run0_eq : (box26376_15_gram42_left.bind (run row26376Orientation.signs 32 0xb06460a2a062a0b1a2818261a62121b082a0a6b8a297a1b586b3ba53804386b192b1a0b182a1ba81b261603121b0a9b898a5a39563b484b391b381b3b95385b163b153b1b431b031)) = box26376_15_gram43_run0 := by decide +kernel

private def box26376_15_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_15_gram43_run0.bind (run row26376Orientation.signs 4 0xb06460a2a062a0b1))).map Grid.toRows)
private def box26376_15_gram43_run32 : Option (Grid 12) := box26376_15_gram43_run32Rows.map Grid.ofRows
private theorem box26376_15_gram43_run32_eq : (box26376_15_gram43_run0.bind (run row26376Orientation.signs 4 0xb06460a2a062a0b1)) = box26376_15_gram43_run32 := by decide +kernel

private theorem box26376_15_gram43_run : box26376_15_gram42_left.bind (run row26376Orientation.signs 36 0xb06460a2a062a0b1a2818261a62121b082a0a6b8a297a1b586b3ba53804386b192b1a0b182a1ba81b261603121b0a9b898a5a39563b484b391b381b3b95385b163b153b1b431b031) = box26376_15_gram43_run32 :=
  run_from_eq row26376Orientation.signs 32 4 0xb06460a2a062a0b1a2818261a62121b082a0a6b8a297a1b586b3ba53804386b192b1a0b182a1ba81b261603121b0a9b898a5a39563b484b391b381b3b95385b163b153b1b431b031 box26376_15_gram43_run0_eq (box26376_15_gram43_run32_eq)

def box26376_15_gram43 : Tree 12 := .close 36 0xb06460a2a062a0b1a2818261a62121b082a0a6b8a297a1b586b3ba53804386b192b1a0b182a1ba81b261603121b0a9b898a5a39563b484b391b381b3b95385b163b153b1b431b031
private theorem box26376_15_gram43_checked : box26376_15_gram43.checkToFrom row26376Orientation.signs (fun _ => false) box26376_15_gram42_left = true :=
  Tree.checkToFrom_close_eq box26376_15_gram43_run (by decide +kernel)

private def box26376_15_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_15_gram42_right.bind (run row26376Orientation.signs 22 0x321032b921b992a7a29792b1b261a26121b0a9b8a6b8ba83ba5386b1b26121b061b5a39581b3b95353b1b031))).map Grid.toRows)
private def box26376_15_gram44_run0 : Option (Grid 12) := box26376_15_gram44_run0Rows.map Grid.ofRows
private theorem box26376_15_gram44_run0_eq : (box26376_15_gram42_right.bind (run row26376Orientation.signs 22 0x321032b921b992a7a29792b1b261a26121b0a9b8a6b8ba83ba5386b1b26121b061b5a39581b3b95353b1b031)) = box26376_15_gram44_run0 := by decide +kernel

private theorem box26376_15_gram44_run : box26376_15_gram42_right.bind (run row26376Orientation.signs 22 0x321032b921b992a7a29792b1b261a26121b0a9b8a6b8ba83ba5386b1b26121b061b5a39581b3b95353b1b031) = box26376_15_gram44_run0 :=
  box26376_15_gram44_run0_eq

def box26376_15_gram44 : Tree 12 := .close 22 0x321032b921b992a7a29792b1b261a26121b0a9b8a6b8ba83ba5386b1b26121b061b5a39581b3b95353b1b031
private theorem box26376_15_gram44_checked : box26376_15_gram44.checkToFrom row26376Orientation.signs (fun _ => false) box26376_15_gram42_right = true :=
  Tree.checkToFrom_close_eq box26376_15_gram44_run (by decide +kernel)

def box26376_15_gram42 : Tree 12 := .split 27 0x92a7a297a9b892a798a5a9b398b3ba83ba5398b185b19840a39590b4a9b398b385b384b381b380b3ba83b953854354b153b1b431b031 1 11 (106754391668768) box26376_15_gram43 box26376_15_gram44
private theorem box26376_15_gram42_checked : box26376_15_gram42.checkToFrom row26376Orientation.signs (fun _ => false) box26376_15_gram38_right = true :=
  Tree.checkToFrom_split_eq box26376_15_gram42_run box26376_15_gram42_left_eq box26376_15_gram42_right_eq box26376_15_gram43_checked box26376_15_gram44_checked

def box26376_15_gram38 : Tree 12 := .split 14 0xa395a9b1ba83a395a9b1ba818143a3b861b584b391b353b1ba81b431 3 11 (-57814770123587) box26376_15_gram39 box26376_15_gram42
private theorem box26376_15_gram38_checked : box26376_15_gram38.checkToFrom row26376Orientation.signs (fun _ => false) box26376_15_gram34_right = true :=
  Tree.checkToFrom_split_eq box26376_15_gram38_run box26376_15_gram38_left_eq box26376_15_gram38_right_eq box26376_15_gram39_checked box26376_15_gram42_checked

def box26376_15_gram34 : Tree 12 := .split 4 0xa0b563b150b1b031 1 11 (100704258570477) box26376_15_gram35 box26376_15_gram38
theorem box26376_15_gram34_checked : box26376_15_gram34.checkToFrom row26376Orientation.signs (fun _ => false) box26376_15_gram33_left = true :=
  Tree.checkToFrom_split_eq box26376_15_gram34_run box26376_15_gram34_left_eq box26376_15_gram34_right_eq box26376_15_gram35_checked box26376_15_gram38_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
