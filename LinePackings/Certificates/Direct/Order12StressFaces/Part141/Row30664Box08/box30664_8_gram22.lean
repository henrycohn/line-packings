module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30664Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30664Box08.Bounds

/-! # Gram checks for row 30664 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30664_8_gram22_run : box30664_8_gram0_right.bind (run row30664Orientation.signs 0 0x0) = box30664_8_gram0_right :=
  run_from_zero row30664Orientation.signs 0 box30664_8_gram0_right

private def box30664_8_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_8_gram0_right 0 0 9 11 (-142354392380234) false).map Grid.toRows)
private def box30664_8_gram22_left : Option (Grid 12) := box30664_8_gram22_leftRows.map Grid.ofRows
private theorem box30664_8_gram22_left_eq : splitChild? row30664Orientation.signs box30664_8_gram0_right 0 0 9 11 (-142354392380234) false = box30664_8_gram22_left := by decide +kernel

private def box30664_8_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_8_gram0_right 0 0 9 11 (-142354392380234) true).map Grid.toRows)
private def box30664_8_gram22_right : Option (Grid 12) := box30664_8_gram22_rightRows.map Grid.ofRows
private theorem box30664_8_gram22_right_eq : splitChild? row30664Orientation.signs box30664_8_gram0_right 0 0 9 11 (-142354392380234) true = box30664_8_gram22_right := by decide +kernel

private def box30664_8_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_8_gram22_left.bind (run row30664Orientation.signs 3 0x7192b596b195))).map Grid.toRows)
private def box30664_8_gram23_run0 : Option (Grid 12) := box30664_8_gram23_run0Rows.map Grid.ofRows
private theorem box30664_8_gram23_run0_eq : (box30664_8_gram22_left.bind (run row30664Orientation.signs 3 0x7192b596b195)) = box30664_8_gram23_run0 := by decide +kernel

private theorem box30664_8_gram23_run : box30664_8_gram22_left.bind (run row30664Orientation.signs 3 0x7192b596b195) = box30664_8_gram23_run0 :=
  box30664_8_gram23_run0_eq

private def box30664_8_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_8_gram23_run0 0 0 6 7 (162539828117554) false).map Grid.toRows)
private def box30664_8_gram23_left : Option (Grid 12) := box30664_8_gram23_leftRows.map Grid.ofRows
private theorem box30664_8_gram23_left_eq : splitChild? row30664Orientation.signs box30664_8_gram23_run0 0 0 6 7 (162539828117554) false = box30664_8_gram23_left := by decide +kernel

private def box30664_8_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_8_gram23_run0 0 0 6 7 (162539828117554) true).map Grid.toRows)
private def box30664_8_gram23_right : Option (Grid 12) := box30664_8_gram23_rightRows.map Grid.ofRows
private theorem box30664_8_gram23_right_eq : splitChild? row30664Orientation.signs box30664_8_gram23_run0 0 0 6 7 (162539828117554) true = box30664_8_gram23_right := by decide +kernel

private def box30664_8_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_8_gram23_left.bind (run row30664Orientation.signs 1 0xb276))).map Grid.toRows)
private def box30664_8_gram24_run0 : Option (Grid 12) := box30664_8_gram24_run0Rows.map Grid.ofRows
private theorem box30664_8_gram24_run0_eq : (box30664_8_gram23_left.bind (run row30664Orientation.signs 1 0xb276)) = box30664_8_gram24_run0 := by decide +kernel

private theorem box30664_8_gram24_run : box30664_8_gram23_left.bind (run row30664Orientation.signs 1 0xb276) = box30664_8_gram24_run0 :=
  box30664_8_gram24_run0_eq

private def box30664_8_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_8_gram24_run0 0 0 9 11 (-175287753200971) false).map Grid.toRows)
private def box30664_8_gram24_left : Option (Grid 12) := box30664_8_gram24_leftRows.map Grid.ofRows
private theorem box30664_8_gram24_left_eq : splitChild? row30664Orientation.signs box30664_8_gram24_run0 0 0 9 11 (-175287753200971) false = box30664_8_gram24_left := by decide +kernel

private def box30664_8_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_8_gram24_run0 0 0 9 11 (-175287753200971) true).map Grid.toRows)
private def box30664_8_gram24_right : Option (Grid 12) := box30664_8_gram24_rightRows.map Grid.ofRows
private theorem box30664_8_gram24_right_eq : splitChild? row30664Orientation.signs box30664_8_gram24_run0 0 0 9 11 (-175287753200971) true = box30664_8_gram24_right := by decide +kernel

private def box30664_8_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_8_gram24_left.bind (run row30664Orientation.signs 6 0x64b7b47373b6b3a9b596b093))).map Grid.toRows)
private def box30664_8_gram25_run0 : Option (Grid 12) := box30664_8_gram25_run0Rows.map Grid.ofRows
private theorem box30664_8_gram25_run0_eq : (box30664_8_gram24_left.bind (run row30664Orientation.signs 6 0x64b7b47373b6b3a9b596b093)) = box30664_8_gram25_run0 := by decide +kernel

private theorem box30664_8_gram25_run : box30664_8_gram24_left.bind (run row30664Orientation.signs 6 0x64b7b47373b6b3a9b596b093) = box30664_8_gram25_run0 :=
  box30664_8_gram25_run0_eq

private def box30664_8_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_8_gram25_run0 0 0 6 7 (139699185165478) false).map Grid.toRows)
private def box30664_8_gram25_left : Option (Grid 12) := box30664_8_gram25_leftRows.map Grid.ofRows
private theorem box30664_8_gram25_left_eq : splitChild? row30664Orientation.signs box30664_8_gram25_run0 0 0 6 7 (139699185165478) false = box30664_8_gram25_left := by decide +kernel

private def box30664_8_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_8_gram25_run0 0 0 6 7 (139699185165478) true).map Grid.toRows)
private def box30664_8_gram25_right : Option (Grid 12) := box30664_8_gram25_rightRows.map Grid.ofRows
private theorem box30664_8_gram25_right_eq : splitChild? row30664Orientation.signs box30664_8_gram25_run0 0 0 6 7 (139699185165478) true = box30664_8_gram25_right := by decide +kernel

private def box30664_8_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_8_gram25_left.bind (run row30664Orientation.signs 32 0x5241219042b7b28792b6b8a58295b265a893a5925492b4529452915290525290219098709850a230219480b3a093b04370629452b052905240515041542142b7a2b56095549250924092b45290525041542152904092504142b743762194b4924092a052504154ba64b742b7a2b5b49250924092219042b797b673b6a2b692b652b632b6b276))).map Grid.toRows)
private def box30664_8_gram26_run0 : Option (Grid 12) := box30664_8_gram26_run0Rows.map Grid.ofRows
private theorem box30664_8_gram26_run0_eq : (box30664_8_gram25_left.bind (run row30664Orientation.signs 32 0x5241219042b7b28792b6b8a58295b265a893a5925492b4529452915290525290219098709850a230219480b3a093b04370629452b052905240515041542142b7a2b56095549250924092b45290525041542152904092504142b743762194b4924092a052504154ba64b742b7a2b5b49250924092219042b797b673b6a2b692b652b632b6b276)) = box30664_8_gram26_run0 := by decide +kernel

private def box30664_8_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_8_gram26_run0.bind (run row30664Orientation.signs 32 0x5241219042b7b28792b6b8a58295b265a893a5925492b4529452915290525290219098709850a230219480b3a093b04370629452b052905240515041542142b7a2b560955492))).map Grid.toRows)
private def box30664_8_gram26_run32 : Option (Grid 12) := box30664_8_gram26_run32Rows.map Grid.ofRows
private theorem box30664_8_gram26_run32_eq : (box30664_8_gram26_run0.bind (run row30664Orientation.signs 32 0x5241219042b7b28792b6b8a58295b265a893a5925492b4529452915290525290219098709850a230219480b3a093b04370629452b052905240515041542142b7a2b560955492)) = box30664_8_gram26_run32 := by decide +kernel

private def box30664_8_gram26_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_8_gram26_run32.bind (run row30664Orientation.signs 3 0x5241219042b7))).map Grid.toRows)
private def box30664_8_gram26_run64 : Option (Grid 12) := box30664_8_gram26_run64Rows.map Grid.ofRows
private theorem box30664_8_gram26_run64_eq : (box30664_8_gram26_run32.bind (run row30664Orientation.signs 3 0x5241219042b7)) = box30664_8_gram26_run64 := by decide +kernel

private theorem box30664_8_gram26_run : box30664_8_gram25_left.bind (run row30664Orientation.signs 67 0x5241219042b7b28792b6b8a58295b265a893a5925492b4529452915290525290219098709850a230219480b3a093b04370629452b052905240515041542142b7a2b56095549250924092b45290525041542152904092504142b743762194b4924092a052504154ba64b742b7a2b5b49250924092219042b797b673b6a2b692b652b632b6b276) = box30664_8_gram26_run64 :=
  run_from_eq row30664Orientation.signs 32 35 0x5241219042b7b28792b6b8a58295b265a893a5925492b4529452915290525290219098709850a230219480b3a093b04370629452b052905240515041542142b7a2b56095549250924092b45290525041542152904092504142b743762194b4924092a052504154ba64b742b7a2b5b49250924092219042b797b673b6a2b692b652b632b6b276 box30664_8_gram26_run0_eq (run_from_eq row30664Orientation.signs 32 3 0x5241219042b7b28792b6b8a58295b265a893a5925492b4529452915290525290219098709850a230219480b3a093b04370629452b052905240515041542142b7a2b560955492 box30664_8_gram26_run32_eq (box30664_8_gram26_run64_eq))

def box30664_8_gram26 : Tree 12 := .close 67 0x5241219042b7b28792b6b8a58295b265a893a5925492b4529452915290525290219098709850a230219480b3a093b04370629452b052905240515041542142b7a2b56095549250924092b45290525041542152904092504142b743762194b4924092a052504154ba64b742b7a2b5b49250924092219042b797b673b6a2b692b652b632b6b276
private theorem box30664_8_gram26_checked : box30664_8_gram26.checkToFrom row30664Orientation.signs (fun _ => false) box30664_8_gram25_left = true :=
  Tree.checkToFrom_close_eq box30664_8_gram26_run (by decide +kernel)

private def box30664_8_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_8_gram25_right.bind (run row30664Orientation.signs 32 0x921092b621b59165b143614361524391b251b43143b031b0529021909165b1746143b1526152b052905252b1504131205496329471942194b1746473b0437192409294ba42b7b4a74376a7b571942194a7647364b192219064b74297a7b697b675b673b692b652b6b4964376b2766473))).map Grid.toRows)
private def box30664_8_gram27_run0 : Option (Grid 12) := box30664_8_gram27_run0Rows.map Grid.ofRows
private theorem box30664_8_gram27_run0_eq : (box30664_8_gram25_right.bind (run row30664Orientation.signs 32 0x921092b621b59165b143614361524391b251b43143b031b0529021909165b1746143b1526152b052905252b1504131205496329471942194b1746473b0437192409294ba42b7b4a74376a7b571942194a7647364b192219064b74297a7b697b675b673b692b652b6b4964376b2766473)) = box30664_8_gram27_run0 := by decide +kernel

private def box30664_8_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_8_gram27_run0.bind (run row30664Orientation.signs 24 0x921092b621b59165b143614361524391b251b43143b031b0529021909165b1746143b1526152b052905252b150413120))).map Grid.toRows)
private def box30664_8_gram27_run32 : Option (Grid 12) := box30664_8_gram27_run32Rows.map Grid.ofRows
private theorem box30664_8_gram27_run32_eq : (box30664_8_gram27_run0.bind (run row30664Orientation.signs 24 0x921092b621b59165b143614361524391b251b43143b031b0529021909165b1746143b1526152b052905252b150413120)) = box30664_8_gram27_run32 := by decide +kernel

private theorem box30664_8_gram27_run : box30664_8_gram25_right.bind (run row30664Orientation.signs 56 0x921092b621b59165b143614361524391b251b43143b031b0529021909165b1746143b1526152b052905252b1504131205496329471942194b1746473b0437192409294ba42b7b4a74376a7b571942194a7647364b192219064b74297a7b697b675b673b692b652b6b4964376b2766473) = box30664_8_gram27_run32 :=
  run_from_eq row30664Orientation.signs 32 24 0x921092b621b59165b143614361524391b251b43143b031b0529021909165b1746143b1526152b052905252b1504131205496329471942194b1746473b0437192409294ba42b7b4a74376a7b571942194a7647364b192219064b74297a7b697b675b673b692b652b6b4964376b2766473 box30664_8_gram27_run0_eq (box30664_8_gram27_run32_eq)

def box30664_8_gram27 : Tree 12 := .close 56 0x921092b621b59165b143614361524391b251b43143b031b0529021909165b1746143b1526152b052905252b1504131205496329471942194b1746473b0437192409294ba42b7b4a74376a7b571942194a7647364b192219064b74297a7b697b675b673b692b652b6b4964376b2766473
private theorem box30664_8_gram27_checked : box30664_8_gram27.checkToFrom row30664Orientation.signs (fun _ => false) box30664_8_gram25_right = true :=
  Tree.checkToFrom_close_eq box30664_8_gram27_run (by decide +kernel)

def box30664_8_gram25 : Tree 12 := .split 6 0x64b7b47373b6b3a9b596b093 6 7 (139699185165478) box30664_8_gram26 box30664_8_gram27
private theorem box30664_8_gram25_checked : box30664_8_gram25.checkToFrom row30664Orientation.signs (fun _ => false) box30664_8_gram24_left = true :=
  Tree.checkToFrom_split_eq box30664_8_gram25_run box30664_8_gram25_left_eq box30664_8_gram25_right_eq box30664_8_gram26_checked box30664_8_gram27_checked

private def box30664_8_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_8_gram24_right.bind (run row30664Orientation.signs 32 0x9230321031b881b721b7b18792b632b6b19671b561b581956195b1759065b2946194b17450b37192b0926072b06291429042429150412190912054ba53b875a842b7b4a792b6a8b598b5a7b581b5b8a5b175b29471942194b09470946094b174b093a792b492b1927192409242914091219094baa2b9b3a9a5b864b742b7649798b697b675b6a2b692b6b596b294b492))).map Grid.toRows)
private def box30664_8_gram28_run0 : Option (Grid 12) := box30664_8_gram28_run0Rows.map Grid.ofRows
private theorem box30664_8_gram28_run0_eq : (box30664_8_gram24_right.bind (run row30664Orientation.signs 32 0x9230321031b881b721b7b18792b632b6b19671b561b581956195b1759065b2946194b17450b37192b0926072b06291429042429150412190912054ba53b875a842b7b4a792b6a8b598b5a7b581b5b8a5b175b29471942194b09470946094b174b093a792b492b1927192409242914091219094baa2b9b3a9a5b864b742b7649798b697b675b6a2b692b6b596b294b492)) = box30664_8_gram28_run0 := by decide +kernel

private def box30664_8_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_8_gram28_run0.bind (run row30664Orientation.signs 32 0x9230321031b881b721b7b18792b632b6b19671b561b581956195b1759065b2946194b17450b37192b0926072b06291429042429150412190912054ba53b875a842b7b4a792b6a8b598b5a7b581b5b8a5))).map Grid.toRows)
private def box30664_8_gram28_run32 : Option (Grid 12) := box30664_8_gram28_run32Rows.map Grid.ofRows
private theorem box30664_8_gram28_run32_eq : (box30664_8_gram28_run0.bind (run row30664Orientation.signs 32 0x9230321031b881b721b7b18792b632b6b19671b561b581956195b1759065b2946194b17450b37192b0926072b06291429042429150412190912054ba53b875a842b7b4a792b6a8b598b5a7b581b5b8a5)) = box30664_8_gram28_run32 := by decide +kernel

private def box30664_8_gram28_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_8_gram28_run32.bind (run row30664Orientation.signs 8 0x9230321031b881b721b7b18792b632b6))).map Grid.toRows)
private def box30664_8_gram28_run64 : Option (Grid 12) := box30664_8_gram28_run64Rows.map Grid.ofRows
private theorem box30664_8_gram28_run64_eq : (box30664_8_gram28_run32.bind (run row30664Orientation.signs 8 0x9230321031b881b721b7b18792b632b6)) = box30664_8_gram28_run64 := by decide +kernel

private theorem box30664_8_gram28_run : box30664_8_gram24_right.bind (run row30664Orientation.signs 72 0x9230321031b881b721b7b18792b632b6b19671b561b581956195b1759065b2946194b17450b37192b0926072b06291429042429150412190912054ba53b875a842b7b4a792b6a8b598b5a7b581b5b8a5b175b29471942194b09470946094b174b093a792b492b1927192409242914091219094baa2b9b3a9a5b864b742b7649798b697b675b6a2b692b6b596b294b492) = box30664_8_gram28_run64 :=
  run_from_eq row30664Orientation.signs 32 40 0x9230321031b881b721b7b18792b632b6b19671b561b581956195b1759065b2946194b17450b37192b0926072b06291429042429150412190912054ba53b875a842b7b4a792b6a8b598b5a7b581b5b8a5b175b29471942194b09470946094b174b093a792b492b1927192409242914091219094baa2b9b3a9a5b864b742b7649798b697b675b6a2b692b6b596b294b492 box30664_8_gram28_run0_eq (run_from_eq row30664Orientation.signs 32 8 0x9230321031b881b721b7b18792b632b6b19671b561b581956195b1759065b2946194b17450b37192b0926072b06291429042429150412190912054ba53b875a842b7b4a792b6a8b598b5a7b581b5b8a5 box30664_8_gram28_run32_eq (box30664_8_gram28_run64_eq))

def box30664_8_gram28 : Tree 12 := .close 72 0x9230321031b881b721b7b18792b632b6b19671b561b581956195b1759065b2946194b17450b37192b0926072b06291429042429150412190912054ba53b875a842b7b4a792b6a8b598b5a7b581b5b8a5b175b29471942194b09470946094b174b093a792b492b1927192409242914091219094baa2b9b3a9a5b864b742b7649798b697b675b6a2b692b6b596b294b492
private theorem box30664_8_gram28_checked : box30664_8_gram28.checkToFrom row30664Orientation.signs (fun _ => false) box30664_8_gram24_right = true :=
  Tree.checkToFrom_close_eq box30664_8_gram28_run (by decide +kernel)

def box30664_8_gram24 : Tree 12 := .split 1 0xb276 9 11 (-175287753200971) box30664_8_gram25 box30664_8_gram28
private theorem box30664_8_gram24_checked : box30664_8_gram24.checkToFrom row30664Orientation.signs (fun _ => false) box30664_8_gram23_left = true :=
  Tree.checkToFrom_split_eq box30664_8_gram24_run box30664_8_gram24_left_eq box30664_8_gram24_right_eq box30664_8_gram25_checked box30664_8_gram28_checked

private def box30664_8_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_8_gram23_right.bind (run row30664Orientation.signs 32 0x50b252b1b051504121b0b21054b721975097409752b675a6b1759175b07597a47194a6749764926464b3b143b04394a271927062409131b0219063a9b0a8a2b7b4a7a697649743a6b276a7b57695b275b1759175b1a4a19471946094a674a7649764926480b394a26072b052409164b7a2b7b4a7a697a5976497a097509752b6b2765276769591758075a7b497a4b0a4a174504154b7b4a7a097a7b5b2757194709297b675b652b6b276))).map Grid.toRows)
private def box30664_8_gram29_run0 : Option (Grid 12) := box30664_8_gram29_run0Rows.map Grid.ofRows
private theorem box30664_8_gram29_run0_eq : (box30664_8_gram23_right.bind (run row30664Orientation.signs 32 0x50b252b1b051504121b0b21054b721975097409752b675a6b1759175b07597a47194a6749764926464b3b143b04394a271927062409131b0219063a9b0a8a2b7b4a7a697649743a6b276a7b57695b275b1759175b1a4a19471946094a674a7649764926480b394a26072b052409164b7a2b7b4a7a697a5976497a097509752b6b2765276769591758075a7b497a4b0a4a174504154b7b4a7a097a7b5b2757194709297b675b652b6b276)) = box30664_8_gram29_run0 := by decide +kernel

private def box30664_8_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_8_gram29_run0.bind (run row30664Orientation.signs 32 0x50b252b1b051504121b0b21054b721975097409752b675a6b1759175b07597a47194a6749764926464b3b143b04394a271927062409131b0219063a9b0a8a2b7b4a7a697649743a6b276a7b57695b275b1759175b1a4a19471946094a674a7649764926480b394a26072))).map Grid.toRows)
private def box30664_8_gram29_run32 : Option (Grid 12) := box30664_8_gram29_run32Rows.map Grid.ofRows
private theorem box30664_8_gram29_run32_eq : (box30664_8_gram29_run0.bind (run row30664Orientation.signs 32 0x50b252b1b051504121b0b21054b721975097409752b675a6b1759175b07597a47194a6749764926464b3b143b04394a271927062409131b0219063a9b0a8a2b7b4a7a697649743a6b276a7b57695b275b1759175b1a4a19471946094a674a7649764926480b394a26072)) = box30664_8_gram29_run32 := by decide +kernel

private def box30664_8_gram29_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_8_gram29_run32.bind (run row30664Orientation.signs 21 0x50b252b1b051504121b0b21054b721975097409752b675a6b1759175b07597a47194a6749764926464b3))).map Grid.toRows)
private def box30664_8_gram29_run64 : Option (Grid 12) := box30664_8_gram29_run64Rows.map Grid.ofRows
private theorem box30664_8_gram29_run64_eq : (box30664_8_gram29_run32.bind (run row30664Orientation.signs 21 0x50b252b1b051504121b0b21054b721975097409752b675a6b1759175b07597a47194a6749764926464b3)) = box30664_8_gram29_run64 := by decide +kernel

private theorem box30664_8_gram29_run : box30664_8_gram23_right.bind (run row30664Orientation.signs 85 0x50b252b1b051504121b0b21054b721975097409752b675a6b1759175b07597a47194a6749764926464b3b143b04394a271927062409131b0219063a9b0a8a2b7b4a7a697649743a6b276a7b57695b275b1759175b1a4a19471946094a674a7649764926480b394a26072b052409164b7a2b7b4a7a697a5976497a097509752b6b2765276769591758075a7b497a4b0a4a174504154b7b4a7a097a7b5b2757194709297b675b652b6b276) = box30664_8_gram29_run64 :=
  run_from_eq row30664Orientation.signs 32 53 0x50b252b1b051504121b0b21054b721975097409752b675a6b1759175b07597a47194a6749764926464b3b143b04394a271927062409131b0219063a9b0a8a2b7b4a7a697649743a6b276a7b57695b275b1759175b1a4a19471946094a674a7649764926480b394a26072b052409164b7a2b7b4a7a697a5976497a097509752b6b2765276769591758075a7b497a4b0a4a174504154b7b4a7a097a7b5b2757194709297b675b652b6b276 box30664_8_gram29_run0_eq (run_from_eq row30664Orientation.signs 32 21 0x50b252b1b051504121b0b21054b721975097409752b675a6b1759175b07597a47194a6749764926464b3b143b04394a271927062409131b0219063a9b0a8a2b7b4a7a697649743a6b276a7b57695b275b1759175b1a4a19471946094a674a7649764926480b394a26072 box30664_8_gram29_run32_eq (box30664_8_gram29_run64_eq))

def box30664_8_gram29 : Tree 12 := .close 85 0x50b252b1b051504121b0b21054b721975097409752b675a6b1759175b07597a47194a6749764926464b3b143b04394a271927062409131b0219063a9b0a8a2b7b4a7a697649743a6b276a7b57695b275b1759175b1a4a19471946094a674a7649764926480b394a26072b052409164b7a2b7b4a7a697a5976497a097509752b6b2765276769591758075a7b497a4b0a4a174504154b7b4a7a097a7b5b2757194709297b675b652b6b276
private theorem box30664_8_gram29_checked : box30664_8_gram29.checkToFrom row30664Orientation.signs (fun _ => false) box30664_8_gram23_right = true :=
  Tree.checkToFrom_close_eq box30664_8_gram29_run (by decide +kernel)

def box30664_8_gram23 : Tree 12 := .split 3 0x7192b596b195 6 7 (162539828117554) box30664_8_gram24 box30664_8_gram29
private theorem box30664_8_gram23_checked : box30664_8_gram23.checkToFrom row30664Orientation.signs (fun _ => false) box30664_8_gram22_left = true :=
  Tree.checkToFrom_split_eq box30664_8_gram23_run box30664_8_gram23_left_eq box30664_8_gram23_right_eq box30664_8_gram24_checked box30664_8_gram29_checked

private def box30664_8_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_8_gram22_right.bind (run row30664Orientation.signs 32 0x704343914351312094ba54ba53b9a5b8b4a773b632b6b596a7b5b3a5b985219494ba53b963a9a5b853a8a7b675b692b6b596b9859853b492a6b953b9b596b294b492))).map Grid.toRows)
private def box30664_8_gram30_run0 : Option (Grid 12) := box30664_8_gram30_run0Rows.map Grid.ofRows
private theorem box30664_8_gram30_run0_eq : (box30664_8_gram22_right.bind (run row30664Orientation.signs 32 0x704343914351312094ba54ba53b9a5b8b4a773b632b6b596a7b5b3a5b985219494ba53b963a9a5b853a8a7b675b692b6b596b9859853b492a6b953b9b596b294b492)) = box30664_8_gram30_run0 := by decide +kernel

private def box30664_8_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_8_gram30_run0.bind (run row30664Orientation.signs 1 0x7043))).map Grid.toRows)
private def box30664_8_gram30_run32 : Option (Grid 12) := box30664_8_gram30_run32Rows.map Grid.ofRows
private theorem box30664_8_gram30_run32_eq : (box30664_8_gram30_run0.bind (run row30664Orientation.signs 1 0x7043)) = box30664_8_gram30_run32 := by decide +kernel

private theorem box30664_8_gram30_run : box30664_8_gram22_right.bind (run row30664Orientation.signs 33 0x704343914351312094ba54ba53b9a5b8b4a773b632b6b596a7b5b3a5b985219494ba53b963a9a5b853a8a7b675b692b6b596b9859853b492a6b953b9b596b294b492) = box30664_8_gram30_run32 :=
  run_from_eq row30664Orientation.signs 32 1 0x704343914351312094ba54ba53b9a5b8b4a773b632b6b596a7b5b3a5b985219494ba53b963a9a5b853a8a7b675b692b6b596b9859853b492a6b953b9b596b294b492 box30664_8_gram30_run0_eq (box30664_8_gram30_run32_eq)

def box30664_8_gram30 : Tree 12 := .close 33 0x704343914351312094ba54ba53b9a5b8b4a773b632b6b596a7b5b3a5b985219494ba53b963a9a5b853a8a7b675b692b6b596b9859853b492a6b953b9b596b294b492
private theorem box30664_8_gram30_checked : box30664_8_gram30.checkToFrom row30664Orientation.signs (fun _ => false) box30664_8_gram22_right = true :=
  Tree.checkToFrom_close_eq box30664_8_gram30_run (by decide +kernel)

def box30664_8_gram22 : Tree 12 := .split 0 0x0 9 11 (-142354392380234) box30664_8_gram23 box30664_8_gram30
theorem box30664_8_gram22_checked : box30664_8_gram22.checkToFrom row30664Orientation.signs (fun _ => false) box30664_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box30664_8_gram22_run box30664_8_gram22_left_eq box30664_8_gram22_right_eq box30664_8_gram23_checked box30664_8_gram30_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
