module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26376Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26376Box07.Bounds

/-! # Gram checks for row 26376 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box26376_7_gram12_run : box26376_7_gram8_right.bind (run row26376Orientation.signs 0 0x0) = box26376_7_gram8_right :=
  run_from_zero row26376Orientation.signs 0 box26376_7_gram8_right

private def box26376_7_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_7_gram8_right 0 0 1 11 (111806179405191) false).map Grid.toRows)
private def box26376_7_gram12_left : Option (Grid 12) := box26376_7_gram12_leftRows.map Grid.ofRows
private theorem box26376_7_gram12_left_eq : splitChild? row26376Orientation.signs box26376_7_gram8_right 0 0 1 11 (111806179405191) false = box26376_7_gram12_left := by decide +kernel

private def box26376_7_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_7_gram8_right 0 0 1 11 (111806179405191) true).map Grid.toRows)
private def box26376_7_gram12_right : Option (Grid 12) := box26376_7_gram12_rightRows.map Grid.ofRows
private theorem box26376_7_gram12_right_eq : splitChild? row26376Orientation.signs box26376_7_gram8_right 0 0 1 11 (111806179405191) true = box26376_7_gram12_right := by decide +kernel

private theorem box26376_7_gram13_run : box26376_7_gram12_left.bind (run row26376Orientation.signs 0 0x0) = box26376_7_gram12_left :=
  run_from_zero row26376Orientation.signs 0 box26376_7_gram12_left

private def box26376_7_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_7_gram12_left 0 0 3 11 (-41790457128673) false).map Grid.toRows)
private def box26376_7_gram13_left : Option (Grid 12) := box26376_7_gram13_leftRows.map Grid.ofRows
private theorem box26376_7_gram13_left_eq : splitChild? row26376Orientation.signs box26376_7_gram12_left 0 0 3 11 (-41790457128673) false = box26376_7_gram13_left := by decide +kernel

private def box26376_7_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_7_gram12_left 0 0 3 11 (-41790457128673) true).map Grid.toRows)
private def box26376_7_gram13_right : Option (Grid 12) := box26376_7_gram13_rightRows.map Grid.ofRows
private theorem box26376_7_gram13_right_eq : splitChild? row26376Orientation.signs box26376_7_gram12_left 0 0 3 11 (-41790457128673) true = box26376_7_gram13_right := by decide +kernel

private def box26376_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_7_gram13_left.bind (run row26376Orientation.signs 4 0xa9b1ba8191b381b3))).map Grid.toRows)
private def box26376_7_gram14_run0 : Option (Grid 12) := box26376_7_gram14_run0Rows.map Grid.ofRows
private theorem box26376_7_gram14_run0_eq : (box26376_7_gram13_left.bind (run row26376Orientation.signs 4 0xa9b1ba8191b381b3)) = box26376_7_gram14_run0 := by decide +kernel

private theorem box26376_7_gram14_run : box26376_7_gram13_left.bind (run row26376Orientation.signs 4 0xa9b1ba8191b381b3) = box26376_7_gram14_run0 :=
  box26376_7_gram14_run0_eq

private def box26376_7_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_7_gram14_run0 0 0 1 11 (98163317499000) false).map Grid.toRows)
private def box26376_7_gram14_left : Option (Grid 12) := box26376_7_gram14_leftRows.map Grid.ofRows
private theorem box26376_7_gram14_left_eq : splitChild? row26376Orientation.signs box26376_7_gram14_run0 0 0 1 11 (98163317499000) false = box26376_7_gram14_left := by decide +kernel

private def box26376_7_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_7_gram14_run0 0 0 1 11 (98163317499000) true).map Grid.toRows)
private def box26376_7_gram14_right : Option (Grid 12) := box26376_7_gram14_rightRows.map Grid.ofRows
private theorem box26376_7_gram14_right_eq : splitChild? row26376Orientation.signs box26376_7_gram14_run0 0 0 1 11 (98163317499000) true = box26376_7_gram14_right := by decide +kernel

private def box26376_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_7_gram14_left.bind (run row26376Orientation.signs 23 0x321032b921b992a7a9b1a2b1b2a1b26121b0a297a1b5a9b192b1ba81b261ba5121b0b21091b381b3b95353b1b031))).map Grid.toRows)
private def box26376_7_gram15_run0 : Option (Grid 12) := box26376_7_gram15_run0Rows.map Grid.ofRows
private theorem box26376_7_gram15_run0_eq : (box26376_7_gram14_left.bind (run row26376Orientation.signs 23 0x321032b921b992a7a9b1a2b1b2a1b26121b0a297a1b5a9b192b1ba81b261ba5121b0b21091b381b3b95353b1b031)) = box26376_7_gram15_run0 := by decide +kernel

private theorem box26376_7_gram15_run : box26376_7_gram14_left.bind (run row26376Orientation.signs 23 0x321032b921b992a7a9b1a2b1b2a1b26121b0a297a1b5a9b192b1ba81b261ba5121b0b21091b381b3b95353b1b031) = box26376_7_gram15_run0 :=
  box26376_7_gram15_run0_eq

def box26376_7_gram15 : Tree 12 := .close 23 0x321032b921b992a7a9b1a2b1b2a1b26121b0a297a1b5a9b192b1ba81b261ba5121b0b21091b381b3b95353b1b031
private theorem box26376_7_gram15_checked : box26376_7_gram15.checkToFrom row26376Orientation.signs (fun _ => false) box26376_7_gram14_left = true :=
  Tree.checkToFrom_close_eq box26376_7_gram15_run (by decide +kernel)

private def box26376_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_7_gram14_right.bind (run row26376Orientation.signs 29 0x92a7a297a9b3ba8398b185b19840321085baa3b8986496b3ba83ba53804386b1904121b061b5a39563b484b391b381b3b95353b1b261b431b031))).map Grid.toRows)
private def box26376_7_gram16_run0 : Option (Grid 12) := box26376_7_gram16_run0Rows.map Grid.ofRows
private theorem box26376_7_gram16_run0_eq : (box26376_7_gram14_right.bind (run row26376Orientation.signs 29 0x92a7a297a9b3ba8398b185b19840321085baa3b8986496b3ba83ba53804386b1904121b061b5a39563b484b391b381b3b95353b1b261b431b031)) = box26376_7_gram16_run0 := by decide +kernel

private theorem box26376_7_gram16_run : box26376_7_gram14_right.bind (run row26376Orientation.signs 29 0x92a7a297a9b3ba8398b185b19840321085baa3b8986496b3ba83ba53804386b1904121b061b5a39563b484b391b381b3b95353b1b261b431b031) = box26376_7_gram16_run0 :=
  box26376_7_gram16_run0_eq

private def box26376_7_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_7_gram16_run0 0 0 3 11 (-52112384956620) false).map Grid.toRows)
private def box26376_7_gram16_left : Option (Grid 12) := box26376_7_gram16_leftRows.map Grid.ofRows
private theorem box26376_7_gram16_left_eq : splitChild? row26376Orientation.signs box26376_7_gram16_run0 0 0 3 11 (-52112384956620) false = box26376_7_gram16_left := by decide +kernel

private def box26376_7_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_7_gram16_run0 0 0 3 11 (-52112384956620) true).map Grid.toRows)
private def box26376_7_gram16_right : Option (Grid 12) := box26376_7_gram16_rightRows.map Grid.ofRows
private theorem box26376_7_gram16_right_eq : splitChild? row26376Orientation.signs box26376_7_gram16_run0 0 0 3 11 (-52112384956620) true = box26376_7_gram16_right := by decide +kernel

private def box26376_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_7_gram16_left.bind (run row26376Orientation.signs 32 0xa062a2818261a041a6218290a2302130a6203210a4b9a3b892a7a297a1b5b9a5326563946094a9b3a6b396b386b365b35293ba83a083ba53b95390438043a26182615261a04121b0a4b9a3b893b892a7a29782b6a6b5a1b5b9a598a5a39563b4a9b398b385b365b3a4b384b381b3ba83ba5363b153b1b431b031))).map Grid.toRows)
private def box26376_7_gram17_run0 : Option (Grid 12) := box26376_7_gram17_run0Rows.map Grid.ofRows
private theorem box26376_7_gram17_run0_eq : (box26376_7_gram16_left.bind (run row26376Orientation.signs 32 0xa062a2818261a041a6218290a2302130a6203210a4b9a3b892a7a297a1b5b9a5326563946094a9b3a6b396b386b365b35293ba83a083ba53b95390438043a26182615261a04121b0a4b9a3b893b892a7a29782b6a6b5a1b5b9a598a5a39563b4a9b398b385b365b3a4b384b381b3ba83ba5363b153b1b431b031)) = box26376_7_gram17_run0 := by decide +kernel

private def box26376_7_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_7_gram17_run0.bind (run row26376Orientation.signs 29 0xa062a2818261a041a6218290a2302130a6203210a4b9a3b892a7a297a1b5b9a5326563946094a9b3a6b396b386b365b35293ba83a083ba53b953))).map Grid.toRows)
private def box26376_7_gram17_run32 : Option (Grid 12) := box26376_7_gram17_run32Rows.map Grid.ofRows
private theorem box26376_7_gram17_run32_eq : (box26376_7_gram17_run0.bind (run row26376Orientation.signs 29 0xa062a2818261a041a6218290a2302130a6203210a4b9a3b892a7a297a1b5b9a5326563946094a9b3a6b396b386b365b35293ba83a083ba53b953)) = box26376_7_gram17_run32 := by decide +kernel

private theorem box26376_7_gram17_run : box26376_7_gram16_left.bind (run row26376Orientation.signs 61 0xa062a2818261a041a6218290a2302130a6203210a4b9a3b892a7a297a1b5b9a5326563946094a9b3a6b396b386b365b35293ba83a083ba53b95390438043a26182615261a04121b0a4b9a3b893b892a7a29782b6a6b5a1b5b9a598a5a39563b4a9b398b385b365b3a4b384b381b3ba83ba5363b153b1b431b031) = box26376_7_gram17_run32 :=
  run_from_eq row26376Orientation.signs 32 29 0xa062a2818261a041a6218290a2302130a6203210a4b9a3b892a7a297a1b5b9a5326563946094a9b3a6b396b386b365b35293ba83a083ba53b95390438043a26182615261a04121b0a4b9a3b893b892a7a29782b6a6b5a1b5b9a598a5a39563b4a9b398b385b365b3a4b384b381b3ba83ba5363b153b1b431b031 box26376_7_gram17_run0_eq (box26376_7_gram17_run32_eq)

def box26376_7_gram17 : Tree 12 := .close 61 0xa062a2818261a041a6218290a2302130a6203210a4b9a3b892a7a297a1b5b9a5326563946094a9b3a6b396b386b365b35293ba83a083ba53b95390438043a26182615261a04121b0a4b9a3b893b892a7a29782b6a6b5a1b5b9a598a5a39563b4a9b398b385b365b3a4b384b381b3ba83ba5363b153b1b431b031
private theorem box26376_7_gram17_checked : box26376_7_gram17.checkToFrom row26376Orientation.signs (fun _ => false) box26376_7_gram16_left = true :=
  Tree.checkToFrom_close_eq box26376_7_gram17_run (by decide +kernel)

private def box26376_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_7_gram16_right.bind (run row26376Orientation.signs 29 0x8621829082302130321032b921b992a7a29786b3804392b1b261a26121b0a9b8a6b598a563b498b385b365b384b3ba83b95363b153b1b431b031))).map Grid.toRows)
private def box26376_7_gram18_run0 : Option (Grid 12) := box26376_7_gram18_run0Rows.map Grid.ofRows
private theorem box26376_7_gram18_run0_eq : (box26376_7_gram16_right.bind (run row26376Orientation.signs 29 0x8621829082302130321032b921b992a7a29786b3804392b1b261a26121b0a9b8a6b598a563b498b385b365b384b3ba83b95363b153b1b431b031)) = box26376_7_gram18_run0 := by decide +kernel

private theorem box26376_7_gram18_run : box26376_7_gram16_right.bind (run row26376Orientation.signs 29 0x8621829082302130321032b921b992a7a29786b3804392b1b261a26121b0a9b8a6b598a563b498b385b365b384b3ba83b95363b153b1b431b031) = box26376_7_gram18_run0 :=
  box26376_7_gram18_run0_eq

def box26376_7_gram18 : Tree 12 := .close 29 0x8621829082302130321032b921b992a7a29786b3804392b1b261a26121b0a9b8a6b598a563b498b385b365b384b3ba83b95363b153b1b431b031
private theorem box26376_7_gram18_checked : box26376_7_gram18.checkToFrom row26376Orientation.signs (fun _ => false) box26376_7_gram16_right = true :=
  Tree.checkToFrom_close_eq box26376_7_gram18_run (by decide +kernel)

def box26376_7_gram16 : Tree 12 := .split 29 0x92a7a297a9b3ba8398b185b19840321085baa3b8986496b3ba83ba53804386b1904121b061b5a39563b484b391b381b3b95353b1b261b431b031 3 11 (-52112384956620) box26376_7_gram17 box26376_7_gram18
private theorem box26376_7_gram16_checked : box26376_7_gram16.checkToFrom row26376Orientation.signs (fun _ => false) box26376_7_gram14_right = true :=
  Tree.checkToFrom_split_eq box26376_7_gram16_run box26376_7_gram16_left_eq box26376_7_gram16_right_eq box26376_7_gram17_checked box26376_7_gram18_checked

def box26376_7_gram14 : Tree 12 := .split 4 0xa9b1ba8191b381b3 1 11 (98163317499000) box26376_7_gram15 box26376_7_gram16
private theorem box26376_7_gram14_checked : box26376_7_gram14.checkToFrom row26376Orientation.signs (fun _ => false) box26376_7_gram13_left = true :=
  Tree.checkToFrom_split_eq box26376_7_gram14_run box26376_7_gram14_left_eq box26376_7_gram14_right_eq box26376_7_gram15_checked box26376_7_gram16_checked

private def box26376_7_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_7_gram13_right.bind (run row26376Orientation.signs 3 0x21b0b493b031))).map Grid.toRows)
private def box26376_7_gram19_run0 : Option (Grid 12) := box26376_7_gram19_run0Rows.map Grid.ofRows
private theorem box26376_7_gram19_run0_eq : (box26376_7_gram13_right.bind (run row26376Orientation.signs 3 0x21b0b493b031)) = box26376_7_gram19_run0 := by decide +kernel

private theorem box26376_7_gram19_run : box26376_7_gram13_right.bind (run row26376Orientation.signs 3 0x21b0b493b031) = box26376_7_gram19_run0 :=
  box26376_7_gram19_run0_eq

private def box26376_7_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_7_gram19_run0 0 0 1 11 (98163317499000) false).map Grid.toRows)
private def box26376_7_gram19_left : Option (Grid 12) := box26376_7_gram19_leftRows.map Grid.ofRows
private theorem box26376_7_gram19_left_eq : splitChild? row26376Orientation.signs box26376_7_gram19_run0 0 0 1 11 (98163317499000) false = box26376_7_gram19_left := by decide +kernel

private def box26376_7_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_7_gram19_run0 0 0 1 11 (98163317499000) true).map Grid.toRows)
private def box26376_7_gram19_right : Option (Grid 12) := box26376_7_gram19_rightRows.map Grid.ofRows
private theorem box26376_7_gram19_right_eq : splitChild? row26376Orientation.signs box26376_7_gram19_run0 0 0 1 11 (98163317499000) true = box26376_7_gram19_right := by decide +kernel

private def box26376_7_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_7_gram19_left.bind (run row26376Orientation.signs 20 0xa297a9b1a2b1b2619240214092302130b210321042b632b6a1b563b490b4ba81ba51b431b031b210))).map Grid.toRows)
private def box26376_7_gram20_run0 : Option (Grid 12) := box26376_7_gram20_run0Rows.map Grid.ofRows
private theorem box26376_7_gram20_run0_eq : (box26376_7_gram19_left.bind (run row26376Orientation.signs 20 0xa297a9b1a2b1b2619240214092302130b210321042b632b6a1b563b490b4ba81ba51b431b031b210)) = box26376_7_gram20_run0 := by decide +kernel

private theorem box26376_7_gram20_run : box26376_7_gram19_left.bind (run row26376Orientation.signs 20 0xa297a9b1a2b1b2619240214092302130b210321042b632b6a1b563b490b4ba81ba51b431b031b210) = box26376_7_gram20_run0 :=
  box26376_7_gram20_run0_eq

def box26376_7_gram20 : Tree 12 := .close 20 0xa297a9b1a2b1b2619240214092302130b210321042b632b6a1b563b490b4ba81ba51b431b031b210
private theorem box26376_7_gram20_checked : box26376_7_gram20.checkToFrom row26376Orientation.signs (fun _ => false) box26376_7_gram19_left = true :=
  Tree.checkToFrom_close_eq box26376_7_gram20_run (by decide +kernel)

private def box26376_7_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_7_gram19_right.bind (run row26376Orientation.signs 32 0x312032b921a892a7a29782b6a1b592b386a1b2a1ba61b261a261a6212140a6b8a29742b692b386a1b2a1ba61b2614231a62121b03210a6b8a29792b3b2a1ba61b261a62121b03210a6b8a29792b3b2a1b26121b03210a29792b3b26121b03210b26121b0b26121b0b26121b0a9b1b26121b0b21061b591b3b95386b153b1ba81b431b031))).map Grid.toRows)
private def box26376_7_gram21_run0 : Option (Grid 12) := box26376_7_gram21_run0Rows.map Grid.ofRows
private theorem box26376_7_gram21_run0_eq : (box26376_7_gram19_right.bind (run row26376Orientation.signs 32 0x312032b921a892a7a29782b6a1b592b386a1b2a1ba61b261a261a6212140a6b8a29742b692b386a1b2a1ba61b2614231a62121b03210a6b8a29792b3b2a1ba61b261a62121b03210a6b8a29792b3b2a1b26121b03210a29792b3b26121b03210b26121b0b26121b0b26121b0a9b1b26121b0b21061b591b3b95386b153b1ba81b431b031)) = box26376_7_gram21_run0 := by decide +kernel

private def box26376_7_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_7_gram21_run0.bind (run row26376Orientation.signs 32 0x312032b921a892a7a29782b6a1b592b386a1b2a1ba61b261a261a6212140a6b8a29742b692b386a1b2a1ba61b2614231a62121b03210a6b8a29792b3b2a1ba61b261a621))).map Grid.toRows)
private def box26376_7_gram21_run32 : Option (Grid 12) := box26376_7_gram21_run32Rows.map Grid.ofRows
private theorem box26376_7_gram21_run32_eq : (box26376_7_gram21_run0.bind (run row26376Orientation.signs 32 0x312032b921a892a7a29782b6a1b592b386a1b2a1ba61b261a261a6212140a6b8a29742b692b386a1b2a1ba61b2614231a62121b03210a6b8a29792b3b2a1ba61b261a621)) = box26376_7_gram21_run32 := by decide +kernel

private def box26376_7_gram21_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_7_gram21_run32.bind (run row26376Orientation.signs 2 0x312032b9))).map Grid.toRows)
private def box26376_7_gram21_run64 : Option (Grid 12) := box26376_7_gram21_run64Rows.map Grid.ofRows
private theorem box26376_7_gram21_run64_eq : (box26376_7_gram21_run32.bind (run row26376Orientation.signs 2 0x312032b9)) = box26376_7_gram21_run64 := by decide +kernel

private theorem box26376_7_gram21_run : box26376_7_gram19_right.bind (run row26376Orientation.signs 66 0x312032b921a892a7a29782b6a1b592b386a1b2a1ba61b261a261a6212140a6b8a29742b692b386a1b2a1ba61b2614231a62121b03210a6b8a29792b3b2a1ba61b261a62121b03210a6b8a29792b3b2a1b26121b03210a29792b3b26121b03210b26121b0b26121b0b26121b0a9b1b26121b0b21061b591b3b95386b153b1ba81b431b031) = box26376_7_gram21_run64 :=
  run_from_eq row26376Orientation.signs 32 34 0x312032b921a892a7a29782b6a1b592b386a1b2a1ba61b261a261a6212140a6b8a29742b692b386a1b2a1ba61b2614231a62121b03210a6b8a29792b3b2a1ba61b261a62121b03210a6b8a29792b3b2a1b26121b03210a29792b3b26121b03210b26121b0b26121b0b26121b0a9b1b26121b0b21061b591b3b95386b153b1ba81b431b031 box26376_7_gram21_run0_eq (run_from_eq row26376Orientation.signs 32 2 0x312032b921a892a7a29782b6a1b592b386a1b2a1ba61b261a261a6212140a6b8a29742b692b386a1b2a1ba61b2614231a62121b03210a6b8a29792b3b2a1ba61b261a621 box26376_7_gram21_run32_eq (box26376_7_gram21_run64_eq))

def box26376_7_gram21 : Tree 12 := .close 66 0x312032b921a892a7a29782b6a1b592b386a1b2a1ba61b261a261a6212140a6b8a29742b692b386a1b2a1ba61b2614231a62121b03210a6b8a29792b3b2a1ba61b261a62121b03210a6b8a29792b3b2a1b26121b03210a29792b3b26121b03210b26121b0b26121b0b26121b0a9b1b26121b0b21061b591b3b95386b153b1ba81b431b031
private theorem box26376_7_gram21_checked : box26376_7_gram21.checkToFrom row26376Orientation.signs (fun _ => false) box26376_7_gram19_right = true :=
  Tree.checkToFrom_close_eq box26376_7_gram21_run (by decide +kernel)

def box26376_7_gram19 : Tree 12 := .split 3 0x21b0b493b031 1 11 (98163317499000) box26376_7_gram20 box26376_7_gram21
private theorem box26376_7_gram19_checked : box26376_7_gram19.checkToFrom row26376Orientation.signs (fun _ => false) box26376_7_gram13_right = true :=
  Tree.checkToFrom_split_eq box26376_7_gram19_run box26376_7_gram19_left_eq box26376_7_gram19_right_eq box26376_7_gram20_checked box26376_7_gram21_checked

def box26376_7_gram13 : Tree 12 := .split 0 0x0 3 11 (-41790457128673) box26376_7_gram14 box26376_7_gram19
private theorem box26376_7_gram13_checked : box26376_7_gram13.checkToFrom row26376Orientation.signs (fun _ => false) box26376_7_gram12_left = true :=
  Tree.checkToFrom_split_eq box26376_7_gram13_run box26376_7_gram13_left_eq box26376_7_gram13_right_eq box26376_7_gram14_checked box26376_7_gram19_checked

private def box26376_7_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_7_gram12_right.bind (run row26376Orientation.signs 21 0xa0b5b16565b1b16565b150b1b16565b1b165b04365b19651b431a6b882b691b561b5b16586b1ba81b261))).map Grid.toRows)
private def box26376_7_gram22_run0 : Option (Grid 12) := box26376_7_gram22_run0Rows.map Grid.ofRows
private theorem box26376_7_gram22_run0_eq : (box26376_7_gram12_right.bind (run row26376Orientation.signs 21 0xa0b5b16565b1b16565b150b1b16565b1b165b04365b19651b431a6b882b691b561b5b16586b1ba81b261)) = box26376_7_gram22_run0 := by decide +kernel

private theorem box26376_7_gram22_run : box26376_7_gram12_right.bind (run row26376Orientation.signs 21 0xa0b5b16565b1b16565b150b1b16565b1b165b04365b19651b431a6b882b691b561b5b16586b1ba81b261) = box26376_7_gram22_run0 :=
  box26376_7_gram22_run0_eq

private def box26376_7_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_7_gram22_run0 0 0 3 11 (-41790457128673) false).map Grid.toRows)
private def box26376_7_gram22_left : Option (Grid 12) := box26376_7_gram22_leftRows.map Grid.ofRows
private theorem box26376_7_gram22_left_eq : splitChild? row26376Orientation.signs box26376_7_gram22_run0 0 0 3 11 (-41790457128673) false = box26376_7_gram22_left := by decide +kernel

private def box26376_7_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_7_gram22_run0 0 0 3 11 (-41790457128673) true).map Grid.toRows)
private def box26376_7_gram22_right : Option (Grid 12) := box26376_7_gram22_rightRows.map Grid.ofRows
private theorem box26376_7_gram22_right_eq : splitChild? row26376Orientation.signs box26376_7_gram22_run0 0 0 3 11 (-41790457128673) true = box26376_7_gram22_right := by decide +kernel

private def box26376_7_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_7_gram22_left.bind (run row26376Orientation.signs 1 0xa3b8))).map Grid.toRows)
private def box26376_7_gram23_run0 : Option (Grid 12) := box26376_7_gram23_run0Rows.map Grid.ofRows
private theorem box26376_7_gram23_run0_eq : (box26376_7_gram22_left.bind (run row26376Orientation.signs 1 0xa3b8)) = box26376_7_gram23_run0 := by decide +kernel

private theorem box26376_7_gram23_run : box26376_7_gram22_left.bind (run row26376Orientation.signs 1 0xa3b8) = box26376_7_gram23_run0 :=
  box26376_7_gram23_run0_eq

private def box26376_7_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_7_gram23_run0 0 0 3 11 (-52112384956620) false).map Grid.toRows)
private def box26376_7_gram23_left : Option (Grid 12) := box26376_7_gram23_leftRows.map Grid.ofRows
private theorem box26376_7_gram23_left_eq : splitChild? row26376Orientation.signs box26376_7_gram23_run0 0 0 3 11 (-52112384956620) false = box26376_7_gram23_left := by decide +kernel

private def box26376_7_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_7_gram23_run0 0 0 3 11 (-52112384956620) true).map Grid.toRows)
private def box26376_7_gram23_right : Option (Grid 12) := box26376_7_gram23_rightRows.map Grid.ofRows
private theorem box26376_7_gram23_right_eq : splitChild? row26376Orientation.signs box26376_7_gram23_run0 0 0 3 11 (-52112384956620) true = box26376_7_gram23_right := by decide +kernel

private def box26376_7_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_7_gram23_left.bind (run row26376Orientation.signs 32 0x312032b992a7a29721a6a6b5b9a5a9b3ba83ba539253a681a261526132502130a3b893b892a7a297a6b5a1b5b9a598a5a39585b392b35293ba83ba535261534121603250b9a5a3956094a9b354b3529352615341504132a054902160a3b892a7a297ba83a083ba5390438043a0419041a4b9ba9892a7a297a1b5b9a5a395a9b398b3ba839143a681a3b893b891a892a7a297a1b5b9a598a5a9b398b385b3ba83ba538561984192a7a495a395a9b381b3ba83814350b1a3b8a3959864a9b384b354b391b3b04353b1b431))).map Grid.toRows)
private def box26376_7_gram24_run0 : Option (Grid 12) := box26376_7_gram24_run0Rows.map Grid.ofRows
private theorem box26376_7_gram24_run0_eq : (box26376_7_gram23_left.bind (run row26376Orientation.signs 32 0x312032b992a7a29721a6a6b5b9a5a9b3ba83ba539253a681a261526132502130a3b893b892a7a297a6b5a1b5b9a598a5a39585b392b35293ba83ba535261534121603250b9a5a3956094a9b354b3529352615341504132a054902160a3b892a7a297ba83a083ba5390438043a0419041a4b9ba9892a7a297a1b5b9a5a395a9b398b3ba839143a681a3b893b891a892a7a297a1b5b9a598a5a9b398b385b3ba83ba538561984192a7a495a395a9b381b3ba83814350b1a3b8a3959864a9b384b354b391b3b04353b1b431)) = box26376_7_gram24_run0 := by decide +kernel

private def box26376_7_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_7_gram24_run0.bind (run row26376Orientation.signs 32 0x312032b992a7a29721a6a6b5b9a5a9b3ba83ba539253a681a261526132502130a3b893b892a7a297a6b5a1b5b9a598a5a39585b392b35293ba83ba535261534121603250b9a5a3956094a9b354b3529352615341504132a054902160a3b892a7a297ba83a083ba5390438043a0419041a4b9ba9892a7a297a1b5b9a5a395a9b398b3ba839143a681a3b8))).map Grid.toRows)
private def box26376_7_gram24_run32 : Option (Grid 12) := box26376_7_gram24_run32Rows.map Grid.ofRows
private theorem box26376_7_gram24_run32_eq : (box26376_7_gram24_run0.bind (run row26376Orientation.signs 32 0x312032b992a7a29721a6a6b5b9a5a9b3ba83ba539253a681a261526132502130a3b893b892a7a297a6b5a1b5b9a598a5a39585b392b35293ba83ba535261534121603250b9a5a3956094a9b354b3529352615341504132a054902160a3b892a7a297ba83a083ba5390438043a0419041a4b9ba9892a7a297a1b5b9a5a395a9b398b3ba839143a681a3b8)) = box26376_7_gram24_run32 := by decide +kernel

private def box26376_7_gram24_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_7_gram24_run32.bind (run row26376Orientation.signs 32 0x312032b992a7a29721a6a6b5b9a5a9b3ba83ba539253a681a261526132502130a3b893b892a7a297a6b5a1b5b9a598a5a39585b392b35293ba83ba535261534121603250b9a5a3956094))).map Grid.toRows)
private def box26376_7_gram24_run64 : Option (Grid 12) := box26376_7_gram24_run64Rows.map Grid.ofRows
private theorem box26376_7_gram24_run64_eq : (box26376_7_gram24_run32.bind (run row26376Orientation.signs 32 0x312032b992a7a29721a6a6b5b9a5a9b3ba83ba539253a681a261526132502130a3b893b892a7a297a6b5a1b5b9a598a5a39585b392b35293ba83ba535261534121603250b9a5a3956094)) = box26376_7_gram24_run64 := by decide +kernel

private def box26376_7_gram24_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_7_gram24_run64.bind (run row26376Orientation.signs 5 0x312032b992a7a29721a6))).map Grid.toRows)
private def box26376_7_gram24_run96 : Option (Grid 12) := box26376_7_gram24_run96Rows.map Grid.ofRows
private theorem box26376_7_gram24_run96_eq : (box26376_7_gram24_run64.bind (run row26376Orientation.signs 5 0x312032b992a7a29721a6)) = box26376_7_gram24_run96 := by decide +kernel

private theorem box26376_7_gram24_run : box26376_7_gram23_left.bind (run row26376Orientation.signs 101 0x312032b992a7a29721a6a6b5b9a5a9b3ba83ba539253a681a261526132502130a3b893b892a7a297a6b5a1b5b9a598a5a39585b392b35293ba83ba535261534121603250b9a5a3956094a9b354b3529352615341504132a054902160a3b892a7a297ba83a083ba5390438043a0419041a4b9ba9892a7a297a1b5b9a5a395a9b398b3ba839143a681a3b893b891a892a7a297a1b5b9a598a5a9b398b385b3ba83ba538561984192a7a495a395a9b381b3ba83814350b1a3b8a3959864a9b384b354b391b3b04353b1b431) = box26376_7_gram24_run96 :=
  run_from_eq row26376Orientation.signs 32 69 0x312032b992a7a29721a6a6b5b9a5a9b3ba83ba539253a681a261526132502130a3b893b892a7a297a6b5a1b5b9a598a5a39585b392b35293ba83ba535261534121603250b9a5a3956094a9b354b3529352615341504132a054902160a3b892a7a297ba83a083ba5390438043a0419041a4b9ba9892a7a297a1b5b9a5a395a9b398b3ba839143a681a3b893b891a892a7a297a1b5b9a598a5a9b398b385b3ba83ba538561984192a7a495a395a9b381b3ba83814350b1a3b8a3959864a9b384b354b391b3b04353b1b431 box26376_7_gram24_run0_eq (run_from_eq row26376Orientation.signs 32 37 0x312032b992a7a29721a6a6b5b9a5a9b3ba83ba539253a681a261526132502130a3b893b892a7a297a6b5a1b5b9a598a5a39585b392b35293ba83ba535261534121603250b9a5a3956094a9b354b3529352615341504132a054902160a3b892a7a297ba83a083ba5390438043a0419041a4b9ba9892a7a297a1b5b9a5a395a9b398b3ba839143a681a3b8 box26376_7_gram24_run32_eq (run_from_eq row26376Orientation.signs 32 5 0x312032b992a7a29721a6a6b5b9a5a9b3ba83ba539253a681a261526132502130a3b893b892a7a297a6b5a1b5b9a598a5a39585b392b35293ba83ba535261534121603250b9a5a3956094 box26376_7_gram24_run64_eq (box26376_7_gram24_run96_eq)))

def box26376_7_gram24 : Tree 12 := .close 101 0x312032b992a7a29721a6a6b5b9a5a9b3ba83ba539253a681a261526132502130a3b893b892a7a297a6b5a1b5b9a598a5a39585b392b35293ba83ba535261534121603250b9a5a3956094a9b354b3529352615341504132a054902160a3b892a7a297ba83a083ba5390438043a0419041a4b9ba9892a7a297a1b5b9a5a395a9b398b3ba839143a681a3b893b891a892a7a297a1b5b9a598a5a9b398b385b3ba83ba538561984192a7a495a395a9b381b3ba83814350b1a3b8a3959864a9b384b354b391b3b04353b1b431
private theorem box26376_7_gram24_checked : box26376_7_gram24.checkToFrom row26376Orientation.signs (fun _ => false) box26376_7_gram23_left = true :=
  Tree.checkToFrom_close_eq box26376_7_gram24_run (by decide +kernel)

private def box26376_7_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_7_gram23_right.bind (run row26376Orientation.signs 26 0x92a7a297a1b5ba8398a5a395a9b385b3ba83ba5385613210a395a9b381b3ba83814352612160a395a9b384b391b3b95353b1b431))).map Grid.toRows)
private def box26376_7_gram25_run0 : Option (Grid 12) := box26376_7_gram25_run0Rows.map Grid.ofRows
private theorem box26376_7_gram25_run0_eq : (box26376_7_gram23_right.bind (run row26376Orientation.signs 26 0x92a7a297a1b5ba8398a5a395a9b385b3ba83ba5385613210a395a9b381b3ba83814352612160a395a9b384b391b3b95353b1b431)) = box26376_7_gram25_run0 := by decide +kernel

private theorem box26376_7_gram25_run : box26376_7_gram23_right.bind (run row26376Orientation.signs 26 0x92a7a297a1b5ba8398a5a395a9b385b3ba83ba5385613210a395a9b381b3ba83814352612160a395a9b384b391b3b95353b1b431) = box26376_7_gram25_run0 :=
  box26376_7_gram25_run0_eq

private def box26376_7_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_7_gram25_run0 0 0 1 11 (121380423473627) false).map Grid.toRows)
private def box26376_7_gram25_left : Option (Grid 12) := box26376_7_gram25_leftRows.map Grid.ofRows
private theorem box26376_7_gram25_left_eq : splitChild? row26376Orientation.signs box26376_7_gram25_run0 0 0 1 11 (121380423473627) false = box26376_7_gram25_left := by decide +kernel

private def box26376_7_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_7_gram25_run0 0 0 1 11 (121380423473627) true).map Grid.toRows)
private def box26376_7_gram25_right : Option (Grid 12) := box26376_7_gram25_rightRows.map Grid.ofRows
private theorem box26376_7_gram25_right_eq : splitChild? row26376Orientation.signs box26376_7_gram25_run0 0 0 1 11 (121380423473627) true = box26376_7_gram25_right := by decide +kernel

private def box26376_7_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_7_gram25_left.bind (run row26376Orientation.signs 32 0x209892a7a29798b3925390538043906292b182a1a281b26182615261603121b0a9b896b893b892a7a29798a5a98563b498b385b384b391b381b3b95398b186b165b153b150b1b431b031))).map Grid.toRows)
private def box26376_7_gram26_run0 : Option (Grid 12) := box26376_7_gram26_run0Rows.map Grid.ofRows
private theorem box26376_7_gram26_run0_eq : (box26376_7_gram25_left.bind (run row26376Orientation.signs 32 0x209892a7a29798b3925390538043906292b182a1a281b26182615261603121b0a9b896b893b892a7a29798a5a98563b498b385b384b391b381b3b95398b186b165b153b150b1b431b031)) = box26376_7_gram26_run0 := by decide +kernel

private def box26376_7_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_7_gram26_run0.bind (run row26376Orientation.signs 5 0x209892a7a29798b39253))).map Grid.toRows)
private def box26376_7_gram26_run32 : Option (Grid 12) := box26376_7_gram26_run32Rows.map Grid.ofRows
private theorem box26376_7_gram26_run32_eq : (box26376_7_gram26_run0.bind (run row26376Orientation.signs 5 0x209892a7a29798b39253)) = box26376_7_gram26_run32 := by decide +kernel

private theorem box26376_7_gram26_run : box26376_7_gram25_left.bind (run row26376Orientation.signs 37 0x209892a7a29798b3925390538043906292b182a1a281b26182615261603121b0a9b896b893b892a7a29798a5a98563b498b385b384b391b381b3b95398b186b165b153b150b1b431b031) = box26376_7_gram26_run32 :=
  run_from_eq row26376Orientation.signs 32 5 0x209892a7a29798b3925390538043906292b182a1a281b26182615261603121b0a9b896b893b892a7a29798a5a98563b498b385b384b391b381b3b95398b186b165b153b150b1b431b031 box26376_7_gram26_run0_eq (box26376_7_gram26_run32_eq)

def box26376_7_gram26 : Tree 12 := .close 37 0x209892a7a29798b3925390538043906292b182a1a281b26182615261603121b0a9b896b893b892a7a29798a5a98563b498b385b384b391b381b3b95398b186b165b153b150b1b431b031
private theorem box26376_7_gram26_checked : box26376_7_gram26.checkToFrom row26376Orientation.signs (fun _ => false) box26376_7_gram25_left = true :=
  Tree.checkToFrom_close_eq box26376_7_gram26_run (by decide +kernel)

private def box26376_7_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_7_gram25_right.bind (run row26376Orientation.signs 32 0x92a7a297a9b392b3ba83ba53b95353b1b261a26121b03250a6b8a3b893b892a7a6b5a1b561b598a5a395b16598b493b4a9b385b3b95386b165b153b150b1ba81b431b031))).map Grid.toRows)
private def box26376_7_gram27_run0 : Option (Grid 12) := box26376_7_gram27_run0Rows.map Grid.ofRows
private theorem box26376_7_gram27_run0_eq : (box26376_7_gram25_right.bind (run row26376Orientation.signs 32 0x92a7a297a9b392b3ba83ba53b95353b1b261a26121b03250a6b8a3b893b892a7a6b5a1b561b598a5a395b16598b493b4a9b385b3b95386b165b153b150b1ba81b431b031)) = box26376_7_gram27_run0 := by decide +kernel

private def box26376_7_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_7_gram27_run0.bind (run row26376Orientation.signs 2 0x92a7a297))).map Grid.toRows)
private def box26376_7_gram27_run32 : Option (Grid 12) := box26376_7_gram27_run32Rows.map Grid.ofRows
private theorem box26376_7_gram27_run32_eq : (box26376_7_gram27_run0.bind (run row26376Orientation.signs 2 0x92a7a297)) = box26376_7_gram27_run32 := by decide +kernel

private theorem box26376_7_gram27_run : box26376_7_gram25_right.bind (run row26376Orientation.signs 34 0x92a7a297a9b392b3ba83ba53b95353b1b261a26121b03250a6b8a3b893b892a7a6b5a1b561b598a5a395b16598b493b4a9b385b3b95386b165b153b150b1ba81b431b031) = box26376_7_gram27_run32 :=
  run_from_eq row26376Orientation.signs 32 2 0x92a7a297a9b392b3ba83ba53b95353b1b261a26121b03250a6b8a3b893b892a7a6b5a1b561b598a5a395b16598b493b4a9b385b3b95386b165b153b150b1ba81b431b031 box26376_7_gram27_run0_eq (box26376_7_gram27_run32_eq)

def box26376_7_gram27 : Tree 12 := .close 34 0x92a7a297a9b392b3ba83ba53b95353b1b261a26121b03250a6b8a3b893b892a7a6b5a1b561b598a5a395b16598b493b4a9b385b3b95386b165b153b150b1ba81b431b031
private theorem box26376_7_gram27_checked : box26376_7_gram27.checkToFrom row26376Orientation.signs (fun _ => false) box26376_7_gram25_right = true :=
  Tree.checkToFrom_close_eq box26376_7_gram27_run (by decide +kernel)

def box26376_7_gram25 : Tree 12 := .split 26 0x92a7a297a1b5ba8398a5a395a9b385b3ba83ba5385613210a395a9b381b3ba83814352612160a395a9b384b391b3b95353b1b431 1 11 (121380423473627) box26376_7_gram26 box26376_7_gram27
private theorem box26376_7_gram25_checked : box26376_7_gram25.checkToFrom row26376Orientation.signs (fun _ => false) box26376_7_gram23_right = true :=
  Tree.checkToFrom_split_eq box26376_7_gram25_run box26376_7_gram25_left_eq box26376_7_gram25_right_eq box26376_7_gram26_checked box26376_7_gram27_checked

def box26376_7_gram23 : Tree 12 := .split 1 0xa3b8 3 11 (-52112384956620) box26376_7_gram24 box26376_7_gram25
private theorem box26376_7_gram23_checked : box26376_7_gram23.checkToFrom row26376Orientation.signs (fun _ => false) box26376_7_gram22_left = true :=
  Tree.checkToFrom_split_eq box26376_7_gram23_run box26376_7_gram23_left_eq box26376_7_gram23_right_eq box26376_7_gram24_checked box26376_7_gram25_checked

private def box26376_7_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_7_gram22_right.bind (run row26376Orientation.signs 2 0x32102160))).map Grid.toRows)
private def box26376_7_gram28_run0 : Option (Grid 12) := box26376_7_gram28_run0Rows.map Grid.ofRows
private theorem box26376_7_gram28_run0_eq : (box26376_7_gram22_right.bind (run row26376Orientation.signs 2 0x32102160)) = box26376_7_gram28_run0 := by decide +kernel

private theorem box26376_7_gram28_run : box26376_7_gram22_right.bind (run row26376Orientation.signs 2 0x32102160) = box26376_7_gram28_run0 :=
  box26376_7_gram28_run0_eq

private def box26376_7_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_7_gram28_run0 0 0 3 11 (-31468529300727) false).map Grid.toRows)
private def box26376_7_gram28_left : Option (Grid 12) := box26376_7_gram28_leftRows.map Grid.ofRows
private theorem box26376_7_gram28_left_eq : splitChild? row26376Orientation.signs box26376_7_gram28_run0 0 0 3 11 (-31468529300727) false = box26376_7_gram28_left := by decide +kernel

private def box26376_7_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_7_gram28_run0 0 0 3 11 (-31468529300727) true).map Grid.toRows)
private def box26376_7_gram28_right : Option (Grid 12) := box26376_7_gram28_rightRows.map Grid.ofRows
private theorem box26376_7_gram28_right_eq : splitChild? row26376Orientation.signs box26376_7_gram28_run0 0 0 3 11 (-31468529300727) true = box26376_7_gram28_right := by decide +kernel

private def box26376_7_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_7_gram28_left.bind (run row26376Orientation.signs 32 0xa3b5a395a9b3ba83b26182612180a3b5a395a9b3ba8382612180a3b5a395a9b3ba83804382612180a3b5a395a9b3ba8382612180a3b5a395a9b386b384b381b3ba83b953804363b153b18261b431b0312180a3b5a395b165a9b386b365b384b3804363b153b1ba818261b4312180a3b5a395b165a9b386b365b384b381b3804363b153b1ba818261b43121b0a3b5a395b165a9b386b365b384b381b3b95363b153b1ba81b431b031a3b5b16565b385b163b153b1ba818561b16565b381b3814363b163b484b353b1b431))).map Grid.toRows)
private def box26376_7_gram29_run0 : Option (Grid 12) := box26376_7_gram29_run0Rows.map Grid.ofRows
private theorem box26376_7_gram29_run0_eq : (box26376_7_gram28_left.bind (run row26376Orientation.signs 32 0xa3b5a395a9b3ba83b26182612180a3b5a395a9b3ba8382612180a3b5a395a9b3ba83804382612180a3b5a395a9b3ba8382612180a3b5a395a9b386b384b381b3ba83b953804363b153b18261b431b0312180a3b5a395b165a9b386b365b384b3804363b153b1ba818261b4312180a3b5a395b165a9b386b365b384b381b3804363b153b1ba818261b43121b0a3b5a395b165a9b386b365b384b381b3b95363b153b1ba81b431b031a3b5b16565b385b163b153b1ba818561b16565b381b3814363b163b484b353b1b431)) = box26376_7_gram29_run0 := by decide +kernel

private def box26376_7_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_7_gram29_run0.bind (run row26376Orientation.signs 32 0xa3b5a395a9b3ba83b26182612180a3b5a395a9b3ba8382612180a3b5a395a9b3ba83804382612180a3b5a395a9b3ba8382612180a3b5a395a9b386b384b381b3ba83b953804363b153b18261b431b0312180a3b5a395b165a9b386b365b384b3804363b153b1ba818261b4312180a3b5a395b165a9b386b365b384b381b3804363b153b1ba818261b431))).map Grid.toRows)
private def box26376_7_gram29_run32 : Option (Grid 12) := box26376_7_gram29_run32Rows.map Grid.ofRows
private theorem box26376_7_gram29_run32_eq : (box26376_7_gram29_run0.bind (run row26376Orientation.signs 32 0xa3b5a395a9b3ba83b26182612180a3b5a395a9b3ba8382612180a3b5a395a9b3ba83804382612180a3b5a395a9b3ba8382612180a3b5a395a9b386b384b381b3ba83b953804363b153b18261b431b0312180a3b5a395b165a9b386b365b384b3804363b153b1ba818261b4312180a3b5a395b165a9b386b365b384b381b3804363b153b1ba818261b431)) = box26376_7_gram29_run32 := by decide +kernel

private def box26376_7_gram29_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_7_gram29_run32.bind (run row26376Orientation.signs 32 0xa3b5a395a9b3ba83b26182612180a3b5a395a9b3ba8382612180a3b5a395a9b3ba83804382612180a3b5a395a9b3ba8382612180a3b5a395a9b386b384b381b3ba83b953804363b153b1))).map Grid.toRows)
private def box26376_7_gram29_run64 : Option (Grid 12) := box26376_7_gram29_run64Rows.map Grid.ofRows
private theorem box26376_7_gram29_run64_eq : (box26376_7_gram29_run32.bind (run row26376Orientation.signs 32 0xa3b5a395a9b3ba83b26182612180a3b5a395a9b3ba8382612180a3b5a395a9b3ba83804382612180a3b5a395a9b3ba8382612180a3b5a395a9b386b384b381b3ba83b953804363b153b1)) = box26376_7_gram29_run64 := by decide +kernel

private def box26376_7_gram29_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_7_gram29_run64.bind (run row26376Orientation.signs 5 0xa3b5a395a9b3ba83b261))).map Grid.toRows)
private def box26376_7_gram29_run96 : Option (Grid 12) := box26376_7_gram29_run96Rows.map Grid.ofRows
private theorem box26376_7_gram29_run96_eq : (box26376_7_gram29_run64.bind (run row26376Orientation.signs 5 0xa3b5a395a9b3ba83b261)) = box26376_7_gram29_run96 := by decide +kernel

private theorem box26376_7_gram29_run : box26376_7_gram28_left.bind (run row26376Orientation.signs 101 0xa3b5a395a9b3ba83b26182612180a3b5a395a9b3ba8382612180a3b5a395a9b3ba83804382612180a3b5a395a9b3ba8382612180a3b5a395a9b386b384b381b3ba83b953804363b153b18261b431b0312180a3b5a395b165a9b386b365b384b3804363b153b1ba818261b4312180a3b5a395b165a9b386b365b384b381b3804363b153b1ba818261b43121b0a3b5a395b165a9b386b365b384b381b3b95363b153b1ba81b431b031a3b5b16565b385b163b153b1ba818561b16565b381b3814363b163b484b353b1b431) = box26376_7_gram29_run96 :=
  run_from_eq row26376Orientation.signs 32 69 0xa3b5a395a9b3ba83b26182612180a3b5a395a9b3ba8382612180a3b5a395a9b3ba83804382612180a3b5a395a9b3ba8382612180a3b5a395a9b386b384b381b3ba83b953804363b153b18261b431b0312180a3b5a395b165a9b386b365b384b3804363b153b1ba818261b4312180a3b5a395b165a9b386b365b384b381b3804363b153b1ba818261b43121b0a3b5a395b165a9b386b365b384b381b3b95363b153b1ba81b431b031a3b5b16565b385b163b153b1ba818561b16565b381b3814363b163b484b353b1b431 box26376_7_gram29_run0_eq (run_from_eq row26376Orientation.signs 32 37 0xa3b5a395a9b3ba83b26182612180a3b5a395a9b3ba8382612180a3b5a395a9b3ba83804382612180a3b5a395a9b3ba8382612180a3b5a395a9b386b384b381b3ba83b953804363b153b18261b431b0312180a3b5a395b165a9b386b365b384b3804363b153b1ba818261b4312180a3b5a395b165a9b386b365b384b381b3804363b153b1ba818261b431 box26376_7_gram29_run32_eq (run_from_eq row26376Orientation.signs 32 5 0xa3b5a395a9b3ba83b26182612180a3b5a395a9b3ba8382612180a3b5a395a9b3ba83804382612180a3b5a395a9b3ba8382612180a3b5a395a9b386b384b381b3ba83b953804363b153b1 box26376_7_gram29_run64_eq (box26376_7_gram29_run96_eq)))

private def box26376_7_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_7_gram29_run96 0 0 1 11 (121150854251543) false).map Grid.toRows)
private def box26376_7_gram29_left : Option (Grid 12) := box26376_7_gram29_leftRows.map Grid.ofRows
private theorem box26376_7_gram29_left_eq : splitChild? row26376Orientation.signs box26376_7_gram29_run96 0 0 1 11 (121150854251543) false = box26376_7_gram29_left := by decide +kernel

private def box26376_7_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_7_gram29_run96 0 0 1 11 (121150854251543) true).map Grid.toRows)
private def box26376_7_gram29_right : Option (Grid 12) := box26376_7_gram29_rightRows.map Grid.ofRows
private theorem box26376_7_gram29_right_eq : splitChild? row26376Orientation.signs box26376_7_gram29_run96 0 0 1 11 (121150854251543) true = box26376_7_gram29_right := by decide +kernel

private def box26376_7_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_7_gram29_left.bind (run row26376Orientation.signs 26 0xa062a0b1a681a281a08182616031a62121b0a297a1b563b4a9b392b381b380b3b95386b153b1a0b1ba81b261b431b03121b03210))).map Grid.toRows)
private def box26376_7_gram30_run0 : Option (Grid 12) := box26376_7_gram30_run0Rows.map Grid.ofRows
private theorem box26376_7_gram30_run0_eq : (box26376_7_gram29_left.bind (run row26376Orientation.signs 26 0xa062a0b1a681a281a08182616031a62121b0a297a1b563b4a9b392b381b380b3b95386b153b1a0b1ba81b261b431b03121b03210)) = box26376_7_gram30_run0 := by decide +kernel

private theorem box26376_7_gram30_run : box26376_7_gram29_left.bind (run row26376Orientation.signs 26 0xa062a0b1a681a281a08182616031a62121b0a297a1b563b4a9b392b381b380b3b95386b153b1a0b1ba81b261b431b03121b03210) = box26376_7_gram30_run0 :=
  box26376_7_gram30_run0_eq

def box26376_7_gram30 : Tree 12 := .close 26 0xa062a0b1a681a281a08182616031a62121b0a297a1b563b4a9b392b381b380b3b95386b153b1a0b1ba81b261b431b03121b03210
private theorem box26376_7_gram30_checked : box26376_7_gram30.checkToFrom row26376Orientation.signs (fun _ => false) box26376_7_gram29_left = true :=
  Tree.checkToFrom_close_eq box26376_7_gram30_run (by decide +kernel)

private def box26376_7_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_7_gram29_right.bind (run row26376Orientation.signs 32 0x92a7a297a985a9b398b392b3b953a281b261826121b086b5a3b5a1b561b598a5b16598b493b485b384b381b3b953985386b165b153b1ba81b261b431b03121803210))).map Grid.toRows)
private def box26376_7_gram31_run0 : Option (Grid 12) := box26376_7_gram31_run0Rows.map Grid.ofRows
private theorem box26376_7_gram31_run0_eq : (box26376_7_gram29_right.bind (run row26376Orientation.signs 32 0x92a7a297a985a9b398b392b3b953a281b261826121b086b5a3b5a1b561b598a5b16598b493b485b384b381b3b953985386b165b153b1ba81b261b431b03121803210)) = box26376_7_gram31_run0 := by decide +kernel

private def box26376_7_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_7_gram31_run0.bind (run row26376Orientation.signs 1 0x92a7))).map Grid.toRows)
private def box26376_7_gram31_run32 : Option (Grid 12) := box26376_7_gram31_run32Rows.map Grid.ofRows
private theorem box26376_7_gram31_run32_eq : (box26376_7_gram31_run0.bind (run row26376Orientation.signs 1 0x92a7)) = box26376_7_gram31_run32 := by decide +kernel

private theorem box26376_7_gram31_run : box26376_7_gram29_right.bind (run row26376Orientation.signs 33 0x92a7a297a985a9b398b392b3b953a281b261826121b086b5a3b5a1b561b598a5b16598b493b485b384b381b3b953985386b165b153b1ba81b261b431b03121803210) = box26376_7_gram31_run32 :=
  run_from_eq row26376Orientation.signs 32 1 0x92a7a297a985a9b398b392b3b953a281b261826121b086b5a3b5a1b561b598a5b16598b493b485b384b381b3b953985386b165b153b1ba81b261b431b03121803210 box26376_7_gram31_run0_eq (box26376_7_gram31_run32_eq)

def box26376_7_gram31 : Tree 12 := .close 33 0x92a7a297a985a9b398b392b3b953a281b261826121b086b5a3b5a1b561b598a5b16598b493b485b384b381b3b953985386b165b153b1ba81b261b431b03121803210
private theorem box26376_7_gram31_checked : box26376_7_gram31.checkToFrom row26376Orientation.signs (fun _ => false) box26376_7_gram29_right = true :=
  Tree.checkToFrom_close_eq box26376_7_gram31_run (by decide +kernel)

def box26376_7_gram29 : Tree 12 := .split 101 0xa3b5a395a9b3ba83b26182612180a3b5a395a9b3ba8382612180a3b5a395a9b3ba83804382612180a3b5a395a9b3ba8382612180a3b5a395a9b386b384b381b3ba83b953804363b153b18261b431b0312180a3b5a395b165a9b386b365b384b3804363b153b1ba818261b4312180a3b5a395b165a9b386b365b384b381b3804363b153b1ba818261b43121b0a3b5a395b165a9b386b365b384b381b3b95363b153b1ba81b431b031a3b5b16565b385b163b153b1ba818561b16565b381b3814363b163b484b353b1b431 1 11 (121150854251543) box26376_7_gram30 box26376_7_gram31
private theorem box26376_7_gram29_checked : box26376_7_gram29.checkToFrom row26376Orientation.signs (fun _ => false) box26376_7_gram28_left = true :=
  Tree.checkToFrom_split_eq box26376_7_gram29_run box26376_7_gram29_left_eq box26376_7_gram29_right_eq box26376_7_gram30_checked box26376_7_gram31_checked

private def box26376_7_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_7_gram28_right.bind (run row26376Orientation.signs 32 0x906496a290a260a2a972a062a681a081a2612130321032b992a7a297a16596b392b3b953a082a9b186a182a1a681b261a26182616031a62160212180321092a7a297b165a16565b392b391b381438043b261a2618261a62121803210a29784b392b381438043a9b163b153b182a1a681b2618261b43121803210a297b16565b384b382b391b3b9539253a9b186b163b153b182615261b43121803210b16565b38143804363b1826121b063b484b382b391b380b353b1b431b031))).map Grid.toRows)
private def box26376_7_gram32_run0 : Option (Grid 12) := box26376_7_gram32_run0Rows.map Grid.ofRows
private theorem box26376_7_gram32_run0_eq : (box26376_7_gram28_right.bind (run row26376Orientation.signs 32 0x906496a290a260a2a972a062a681a081a2612130321032b992a7a297a16596b392b3b953a082a9b186a182a1a681b261a26182616031a62160212180321092a7a297b165a16565b392b391b381438043b261a2618261a62121803210a29784b392b381438043a9b163b153b182a1a681b2618261b43121803210a297b16565b384b382b391b3b9539253a9b186b163b153b182615261b43121803210b16565b38143804363b1826121b063b484b382b391b380b353b1b431b031)) = box26376_7_gram32_run0 := by decide +kernel

private def box26376_7_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_7_gram32_run0.bind (run row26376Orientation.signs 32 0x906496a290a260a2a972a062a681a081a2612130321032b992a7a297a16596b392b3b953a082a9b186a182a1a681b261a26182616031a62160212180321092a7a297b165a16565b392b391b381438043b261a2618261a62121803210a29784b392b381438043a9b163b153b182a1a681b2618261b43121803210))).map Grid.toRows)
private def box26376_7_gram32_run32 : Option (Grid 12) := box26376_7_gram32_run32Rows.map Grid.ofRows
private theorem box26376_7_gram32_run32_eq : (box26376_7_gram32_run0.bind (run row26376Orientation.signs 32 0x906496a290a260a2a972a062a681a081a2612130321032b992a7a297a16596b392b3b953a082a9b186a182a1a681b261a26182616031a62160212180321092a7a297b165a16565b392b391b381438043b261a2618261a62121803210a29784b392b381438043a9b163b153b182a1a681b2618261b43121803210)) = box26376_7_gram32_run32 := by decide +kernel

private def box26376_7_gram32_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_7_gram32_run32.bind (run row26376Orientation.signs 29 0x906496a290a260a2a972a062a681a081a2612130321032b992a7a297a16596b392b3b953a082a9b186a182a1a681b261a26182616031a6216021))).map Grid.toRows)
private def box26376_7_gram32_run64 : Option (Grid 12) := box26376_7_gram32_run64Rows.map Grid.ofRows
private theorem box26376_7_gram32_run64_eq : (box26376_7_gram32_run32.bind (run row26376Orientation.signs 29 0x906496a290a260a2a972a062a681a081a2612130321032b992a7a297a16596b392b3b953a082a9b186a182a1a681b261a26182616031a6216021)) = box26376_7_gram32_run64 := by decide +kernel

private theorem box26376_7_gram32_run : box26376_7_gram28_right.bind (run row26376Orientation.signs 93 0x906496a290a260a2a972a062a681a081a2612130321032b992a7a297a16596b392b3b953a082a9b186a182a1a681b261a26182616031a62160212180321092a7a297b165a16565b392b391b381438043b261a2618261a62121803210a29784b392b381438043a9b163b153b182a1a681b2618261b43121803210a297b16565b384b382b391b3b9539253a9b186b163b153b182615261b43121803210b16565b38143804363b1826121b063b484b382b391b380b353b1b431b031) = box26376_7_gram32_run64 :=
  run_from_eq row26376Orientation.signs 32 61 0x906496a290a260a2a972a062a681a081a2612130321032b992a7a297a16596b392b3b953a082a9b186a182a1a681b261a26182616031a62160212180321092a7a297b165a16565b392b391b381438043b261a2618261a62121803210a29784b392b381438043a9b163b153b182a1a681b2618261b43121803210a297b16565b384b382b391b3b9539253a9b186b163b153b182615261b43121803210b16565b38143804363b1826121b063b484b382b391b380b353b1b431b031 box26376_7_gram32_run0_eq (run_from_eq row26376Orientation.signs 32 29 0x906496a290a260a2a972a062a681a081a2612130321032b992a7a297a16596b392b3b953a082a9b186a182a1a681b261a26182616031a62160212180321092a7a297b165a16565b392b391b381438043b261a2618261a62121803210a29784b392b381438043a9b163b153b182a1a681b2618261b43121803210 box26376_7_gram32_run32_eq (box26376_7_gram32_run64_eq))

def box26376_7_gram32 : Tree 12 := .close 93 0x906496a290a260a2a972a062a681a081a2612130321032b992a7a297a16596b392b3b953a082a9b186a182a1a681b261a26182616031a62160212180321092a7a297b165a16565b392b391b381438043b261a2618261a62121803210a29784b392b381438043a9b163b153b182a1a681b2618261b43121803210a297b16565b384b382b391b3b9539253a9b186b163b153b182615261b43121803210b16565b38143804363b1826121b063b484b382b391b380b353b1b431b031
private theorem box26376_7_gram32_checked : box26376_7_gram32.checkToFrom row26376Orientation.signs (fun _ => false) box26376_7_gram28_right = true :=
  Tree.checkToFrom_close_eq box26376_7_gram32_run (by decide +kernel)

def box26376_7_gram28 : Tree 12 := .split 2 0x32102160 3 11 (-31468529300727) box26376_7_gram29 box26376_7_gram32
private theorem box26376_7_gram28_checked : box26376_7_gram28.checkToFrom row26376Orientation.signs (fun _ => false) box26376_7_gram22_right = true :=
  Tree.checkToFrom_split_eq box26376_7_gram28_run box26376_7_gram28_left_eq box26376_7_gram28_right_eq box26376_7_gram29_checked box26376_7_gram32_checked

def box26376_7_gram22 : Tree 12 := .split 21 0xa0b5b16565b1b16565b150b1b16565b1b165b04365b19651b431a6b882b691b561b5b16586b1ba81b261 3 11 (-41790457128673) box26376_7_gram23 box26376_7_gram28
private theorem box26376_7_gram22_checked : box26376_7_gram22.checkToFrom row26376Orientation.signs (fun _ => false) box26376_7_gram12_right = true :=
  Tree.checkToFrom_split_eq box26376_7_gram22_run box26376_7_gram22_left_eq box26376_7_gram22_right_eq box26376_7_gram23_checked box26376_7_gram28_checked

def box26376_7_gram12 : Tree 12 := .split 0 0x0 1 11 (111806179405191) box26376_7_gram13 box26376_7_gram22
theorem box26376_7_gram12_checked : box26376_7_gram12.checkToFrom row26376Orientation.signs (fun _ => false) box26376_7_gram8_right = true :=
  Tree.checkToFrom_split_eq box26376_7_gram12_run box26376_7_gram12_left_eq box26376_7_gram12_right_eq box26376_7_gram13_checked box26376_7_gram22_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
