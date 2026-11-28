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
private theorem box26376_15_gram45_run : box26376_15_gram33_right.bind (run row26376Orientation.signs 0 0x0) = box26376_15_gram33_right :=
  run_from_zero row26376Orientation.signs 0 box26376_15_gram33_right

private def box26376_15_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_15_gram33_right 0 0 1 11 (100704258570477) false).map Grid.toRows)
private def box26376_15_gram45_left : Option (Grid 12) := box26376_15_gram45_leftRows.map Grid.ofRows
private theorem box26376_15_gram45_left_eq : splitChild? row26376Orientation.signs box26376_15_gram33_right 0 0 1 11 (100704258570477) false = box26376_15_gram45_left := by decide +kernel

private def box26376_15_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_15_gram33_right 0 0 1 11 (100704258570477) true).map Grid.toRows)
private def box26376_15_gram45_right : Option (Grid 12) := box26376_15_gram45_rightRows.map Grid.ofRows
private theorem box26376_15_gram45_right_eq : splitChild? row26376Orientation.signs box26376_15_gram33_right 0 0 1 11 (100704258570477) true = box26376_15_gram45_right := by decide +kernel

private def box26376_15_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_15_gram45_left.bind (run row26376Orientation.signs 10 0xa9b1321091b321b0b21093b463b4ba81b431b031))).map Grid.toRows)
private def box26376_15_gram46_run0 : Option (Grid 12) := box26376_15_gram46_run0Rows.map Grid.ofRows
private theorem box26376_15_gram46_run0_eq : (box26376_15_gram45_left.bind (run row26376Orientation.signs 10 0xa9b1321091b321b0b21093b463b4ba81b431b031)) = box26376_15_gram46_run0 := by decide +kernel

private theorem box26376_15_gram46_run : box26376_15_gram45_left.bind (run row26376Orientation.signs 10 0xa9b1321091b321b0b21093b463b4ba81b431b031) = box26376_15_gram46_run0 :=
  box26376_15_gram46_run0_eq

private def box26376_15_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_15_gram46_run0 0 0 3 11 (-39189171343597) false).map Grid.toRows)
private def box26376_15_gram46_left : Option (Grid 12) := box26376_15_gram46_leftRows.map Grid.ofRows
private theorem box26376_15_gram46_left_eq : splitChild? row26376Orientation.signs box26376_15_gram46_run0 0 0 3 11 (-39189171343597) false = box26376_15_gram46_left := by decide +kernel

private def box26376_15_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_15_gram46_run0 0 0 3 11 (-39189171343597) true).map Grid.toRows)
private def box26376_15_gram46_right : Option (Grid 12) := box26376_15_gram46_rightRows.map Grid.ofRows
private theorem box26376_15_gram46_right_eq : splitChild? row26376Orientation.signs box26376_15_gram46_run0 0 0 3 11 (-39189171343597) true = box26376_15_gram46_right := by decide +kernel

private def box26376_15_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_15_gram46_left.bind (run row26376Orientation.signs 32 0x90429032925142313290928021808240524052a892a7a29782b642b632b686a5b2a182a1a281ba61b261826152614231a621928021803210a9b8a297a1b598a585b3a9b186b185b192b182a1ba81a681b261826121b0a6b892a7a297a1b5619498b396b386b391b35493ba53b953854381438043a9b198b192b1ba81b261213082b632b6a39593b463b490b46194986496b386b365b384b354b382b381b3b95353b150b1b431b031))).map Grid.toRows)
private def box26376_15_gram47_run0 : Option (Grid 12) := box26376_15_gram47_run0Rows.map Grid.ofRows
private theorem box26376_15_gram47_run0_eq : (box26376_15_gram46_left.bind (run row26376Orientation.signs 32 0x90429032925142313290928021808240524052a892a7a29782b642b632b686a5b2a182a1a281ba61b261826152614231a621928021803210a9b8a297a1b598a585b3a9b186b185b192b182a1ba81a681b261826121b0a6b892a7a297a1b5619498b396b386b391b35493ba53b953854381438043a9b198b192b1ba81b261213082b632b6a39593b463b490b46194986496b386b365b384b354b382b381b3b95353b150b1b431b031)) = box26376_15_gram47_run0 := by decide +kernel

private def box26376_15_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_15_gram47_run0.bind (run row26376Orientation.signs 32 0x90429032925142313290928021808240524052a892a7a29782b642b632b686a5b2a182a1a281ba61b261826152614231a621928021803210a9b8a297a1b598a585b3a9b186b185b192b182a1ba81a681b261826121b0a6b892a7a297a1b5619498b396b386b391b3))).map Grid.toRows)
private def box26376_15_gram47_run32 : Option (Grid 12) := box26376_15_gram47_run32Rows.map Grid.ofRows
private theorem box26376_15_gram47_run32_eq : (box26376_15_gram47_run0.bind (run row26376Orientation.signs 32 0x90429032925142313290928021808240524052a892a7a29782b642b632b686a5b2a182a1a281ba61b261826152614231a621928021803210a9b8a297a1b598a585b3a9b186b185b192b182a1ba81a681b261826121b0a6b892a7a297a1b5619498b396b386b391b3)) = box26376_15_gram47_run32 := by decide +kernel

private def box26376_15_gram47_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_15_gram47_run32.bind (run row26376Orientation.signs 20 0x90429032925142313290928021808240524052a892a7a29782b642b632b686a5b2a182a1a281ba61))).map Grid.toRows)
private def box26376_15_gram47_run64 : Option (Grid 12) := box26376_15_gram47_run64Rows.map Grid.ofRows
private theorem box26376_15_gram47_run64_eq : (box26376_15_gram47_run32.bind (run row26376Orientation.signs 20 0x90429032925142313290928021808240524052a892a7a29782b642b632b686a5b2a182a1a281ba61)) = box26376_15_gram47_run64 := by decide +kernel

private theorem box26376_15_gram47_run : box26376_15_gram46_left.bind (run row26376Orientation.signs 84 0x90429032925142313290928021808240524052a892a7a29782b642b632b686a5b2a182a1a281ba61b261826152614231a621928021803210a9b8a297a1b598a585b3a9b186b185b192b182a1ba81a681b261826121b0a6b892a7a297a1b5619498b396b386b391b35493ba53b953854381438043a9b198b192b1ba81b261213082b632b6a39593b463b490b46194986496b386b365b384b354b382b381b3b95353b150b1b431b031) = box26376_15_gram47_run64 :=
  run_from_eq row26376Orientation.signs 32 52 0x90429032925142313290928021808240524052a892a7a29782b642b632b686a5b2a182a1a281ba61b261826152614231a621928021803210a9b8a297a1b598a585b3a9b186b185b192b182a1ba81a681b261826121b0a6b892a7a297a1b5619498b396b386b391b35493ba53b953854381438043a9b198b192b1ba81b261213082b632b6a39593b463b490b46194986496b386b365b384b354b382b381b3b95353b150b1b431b031 box26376_15_gram47_run0_eq (run_from_eq row26376Orientation.signs 32 20 0x90429032925142313290928021808240524052a892a7a29782b642b632b686a5b2a182a1a281ba61b261826152614231a621928021803210a9b8a297a1b598a585b3a9b186b185b192b182a1ba81a681b261826121b0a6b892a7a297a1b5619498b396b386b391b3 box26376_15_gram47_run32_eq (box26376_15_gram47_run64_eq))

def box26376_15_gram47 : Tree 12 := .close 84 0x90429032925142313290928021808240524052a892a7a29782b642b632b686a5b2a182a1a281ba61b261826152614231a621928021803210a9b8a297a1b598a585b3a9b186b185b192b182a1ba81a681b261826121b0a6b892a7a297a1b5619498b396b386b391b35493ba53b953854381438043a9b198b192b1ba81b261213082b632b6a39593b463b490b46194986496b386b365b384b354b382b381b3b95353b150b1b431b031
private theorem box26376_15_gram47_checked : box26376_15_gram47.checkToFrom row26376Orientation.signs (fun _ => false) box26376_15_gram46_left = true :=
  Tree.checkToFrom_close_eq box26376_15_gram47_run (by decide +kernel)

private def box26376_15_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_15_gram46_right.bind (run row26376Orientation.signs 25 0xa82182a08240823021303210a297a0819240324092304230213092a742b632b6a0b563b490b4b21084b380b350b1b431b031))).map Grid.toRows)
private def box26376_15_gram48_run0 : Option (Grid 12) := box26376_15_gram48_run0Rows.map Grid.ofRows
private theorem box26376_15_gram48_run0_eq : (box26376_15_gram46_right.bind (run row26376Orientation.signs 25 0xa82182a08240823021303210a297a0819240324092304230213092a742b632b6a0b563b490b4b21084b380b350b1b431b031)) = box26376_15_gram48_run0 := by decide +kernel

private theorem box26376_15_gram48_run : box26376_15_gram46_right.bind (run row26376Orientation.signs 25 0xa82182a08240823021303210a297a0819240324092304230213092a742b632b6a0b563b490b4b21084b380b350b1b431b031) = box26376_15_gram48_run0 :=
  box26376_15_gram48_run0_eq

def box26376_15_gram48 : Tree 12 := .close 25 0xa82182a08240823021303210a297a0819240324092304230213092a742b632b6a0b563b490b4b21084b380b350b1b431b031
private theorem box26376_15_gram48_checked : box26376_15_gram48.checkToFrom row26376Orientation.signs (fun _ => false) box26376_15_gram46_right = true :=
  Tree.checkToFrom_close_eq box26376_15_gram48_run (by decide +kernel)

def box26376_15_gram46 : Tree 12 := .split 10 0xa9b1321091b321b0b21093b463b4ba81b431b031 3 11 (-39189171343597) box26376_15_gram47 box26376_15_gram48
private theorem box26376_15_gram46_checked : box26376_15_gram46.checkToFrom row26376Orientation.signs (fun _ => false) box26376_15_gram45_left = true :=
  Tree.checkToFrom_split_eq box26376_15_gram46_run box26376_15_gram46_left_eq box26376_15_gram46_right_eq box26376_15_gram47_checked box26376_15_gram48_checked

private def box26376_15_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_15_gram45_right.bind (run row26376Orientation.signs 1 0x61b5))).map Grid.toRows)
private def box26376_15_gram49_run0 : Option (Grid 12) := box26376_15_gram49_run0Rows.map Grid.ofRows
private theorem box26376_15_gram49_run0_eq : (box26376_15_gram45_right.bind (run row26376Orientation.signs 1 0x61b5)) = box26376_15_gram49_run0 := by decide +kernel

private theorem box26376_15_gram49_run : box26376_15_gram45_right.bind (run row26376Orientation.signs 1 0x61b5) = box26376_15_gram49_run0 :=
  box26376_15_gram49_run0_eq

private def box26376_15_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_15_gram49_run0 0 0 3 11 (-39189171343597) false).map Grid.toRows)
private def box26376_15_gram49_left : Option (Grid 12) := box26376_15_gram49_leftRows.map Grid.ofRows
private theorem box26376_15_gram49_left_eq : splitChild? row26376Orientation.signs box26376_15_gram49_run0 0 0 3 11 (-39189171343597) false = box26376_15_gram49_left := by decide +kernel

private def box26376_15_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_15_gram49_run0 0 0 3 11 (-39189171343597) true).map Grid.toRows)
private def box26376_15_gram49_right : Option (Grid 12) := box26376_15_gram49_rightRows.map Grid.ofRows
private theorem box26376_15_gram49_right_eq : splitChild? row26376Orientation.signs box26376_15_gram49_run0 0 0 3 11 (-39189171343597) true = box26376_15_gram49_right := by decide +kernel

private def box26376_15_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_15_gram49_left.bind (run row26376Orientation.signs 12 0xba53a395a9b1ba818543814384b354b363b153b1b431b031))).map Grid.toRows)
private def box26376_15_gram50_run0 : Option (Grid 12) := box26376_15_gram50_run0Rows.map Grid.ofRows
private theorem box26376_15_gram50_run0_eq : (box26376_15_gram49_left.bind (run row26376Orientation.signs 12 0xba53a395a9b1ba818543814384b354b363b153b1b431b031)) = box26376_15_gram50_run0 := by decide +kernel

private theorem box26376_15_gram50_run : box26376_15_gram49_left.bind (run row26376Orientation.signs 12 0xba53a395a9b1ba818543814384b354b363b153b1b431b031) = box26376_15_gram50_run0 :=
  box26376_15_gram50_run0_eq

private def box26376_15_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_15_gram50_run0 0 0 1 11 (106754391668768) false).map Grid.toRows)
private def box26376_15_gram50_left : Option (Grid 12) := box26376_15_gram50_leftRows.map Grid.ofRows
private theorem box26376_15_gram50_left_eq : splitChild? row26376Orientation.signs box26376_15_gram50_run0 0 0 1 11 (106754391668768) false = box26376_15_gram50_left := by decide +kernel

private def box26376_15_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_15_gram50_run0 0 0 1 11 (106754391668768) true).map Grid.toRows)
private def box26376_15_gram50_right : Option (Grid 12) := box26376_15_gram50_rightRows.map Grid.ofRows
private theorem box26376_15_gram50_right_eq : splitChild? row26376Orientation.signs box26376_15_gram50_run0 0 0 1 11 (106754391668768) true = box26376_15_gram50_right := by decide +kernel

private def box26376_15_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_15_gram50_left.bind (run row26376Orientation.signs 32 0xa982a97292b1b2a182a1a281b261826121b082a0829092a7a297a0b5a98598b386b391b3b9538143804398b192b1b261a26121b0a6b892a798a593b463b491b490b485b384b3b953a9b186b185b153b150b1ba81b261b431b03121b0))).map Grid.toRows)
private def box26376_15_gram51_run0 : Option (Grid 12) := box26376_15_gram51_run0Rows.map Grid.ofRows
private theorem box26376_15_gram51_run0_eq : (box26376_15_gram50_left.bind (run row26376Orientation.signs 32 0xa982a97292b1b2a182a1a281b261826121b082a0829092a7a297a0b5a98598b386b391b3b9538143804398b192b1b261a26121b0a6b892a798a593b463b491b490b485b384b3b953a9b186b185b153b150b1ba81b261b431b03121b0)) = box26376_15_gram51_run0 := by decide +kernel

private def box26376_15_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_15_gram51_run0.bind (run row26376Orientation.signs 14 0xa982a97292b1b2a182a1a281b261826121b082a0829092a7a297a0b5))).map Grid.toRows)
private def box26376_15_gram51_run32 : Option (Grid 12) := box26376_15_gram51_run32Rows.map Grid.ofRows
private theorem box26376_15_gram51_run32_eq : (box26376_15_gram51_run0.bind (run row26376Orientation.signs 14 0xa982a97292b1b2a182a1a281b261826121b082a0829092a7a297a0b5)) = box26376_15_gram51_run32 := by decide +kernel

private theorem box26376_15_gram51_run : box26376_15_gram50_left.bind (run row26376Orientation.signs 46 0xa982a97292b1b2a182a1a281b261826121b082a0829092a7a297a0b5a98598b386b391b3b9538143804398b192b1b261a26121b0a6b892a798a593b463b491b490b485b384b3b953a9b186b185b153b150b1ba81b261b431b03121b0) = box26376_15_gram51_run32 :=
  run_from_eq row26376Orientation.signs 32 14 0xa982a97292b1b2a182a1a281b261826121b082a0829092a7a297a0b5a98598b386b391b3b9538143804398b192b1b261a26121b0a6b892a798a593b463b491b490b485b384b3b953a9b186b185b153b150b1ba81b261b431b03121b0 box26376_15_gram51_run0_eq (box26376_15_gram51_run32_eq)

def box26376_15_gram51 : Tree 12 := .close 46 0xa982a97292b1b2a182a1a281b261826121b082a0829092a7a297a0b5a98598b386b391b3b9538143804398b192b1b261a26121b0a6b892a798a593b463b491b490b485b384b3b953a9b186b185b153b150b1ba81b261b431b03121b0
private theorem box26376_15_gram51_checked : box26376_15_gram51.checkToFrom row26376Orientation.signs (fun _ => false) box26376_15_gram50_left = true :=
  Tree.checkToFrom_close_eq box26376_15_gram51_run (by decide +kernel)

private def box26376_15_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_15_gram50_right.bind (run row26376Orientation.signs 32 0x321032b921a892a7a297a1659253a9b1ba61b261a26182615261a62121b03210a6b8a29782b6a1b586b365b38143a9b192b1ba81b26121b061b563b484b391b381b3b95386b163b153b1b431b031))).map Grid.toRows)
private def box26376_15_gram52_run0 : Option (Grid 12) := box26376_15_gram52_run0Rows.map Grid.ofRows
private theorem box26376_15_gram52_run0_eq : (box26376_15_gram50_right.bind (run row26376Orientation.signs 32 0x321032b921a892a7a297a1659253a9b1ba61b261a26182615261a62121b03210a6b8a29782b6a1b586b365b38143a9b192b1ba81b26121b061b563b484b391b381b3b95386b163b153b1b431b031)) = box26376_15_gram52_run0 := by decide +kernel

private def box26376_15_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_15_gram52_run0.bind (run row26376Orientation.signs 7 0x321032b921a892a7a297a1659253))).map Grid.toRows)
private def box26376_15_gram52_run32 : Option (Grid 12) := box26376_15_gram52_run32Rows.map Grid.ofRows
private theorem box26376_15_gram52_run32_eq : (box26376_15_gram52_run0.bind (run row26376Orientation.signs 7 0x321032b921a892a7a297a1659253)) = box26376_15_gram52_run32 := by decide +kernel

private theorem box26376_15_gram52_run : box26376_15_gram50_right.bind (run row26376Orientation.signs 39 0x321032b921a892a7a297a1659253a9b1ba61b261a26182615261a62121b03210a6b8a29782b6a1b586b365b38143a9b192b1ba81b26121b061b563b484b391b381b3b95386b163b153b1b431b031) = box26376_15_gram52_run32 :=
  run_from_eq row26376Orientation.signs 32 7 0x321032b921a892a7a297a1659253a9b1ba61b261a26182615261a62121b03210a6b8a29782b6a1b586b365b38143a9b192b1ba81b26121b061b563b484b391b381b3b95386b163b153b1b431b031 box26376_15_gram52_run0_eq (box26376_15_gram52_run32_eq)

def box26376_15_gram52 : Tree 12 := .close 39 0x321032b921a892a7a297a1659253a9b1ba61b261a26182615261a62121b03210a6b8a29782b6a1b586b365b38143a9b192b1ba81b26121b061b563b484b391b381b3b95386b163b153b1b431b031
private theorem box26376_15_gram52_checked : box26376_15_gram52.checkToFrom row26376Orientation.signs (fun _ => false) box26376_15_gram50_right = true :=
  Tree.checkToFrom_close_eq box26376_15_gram52_run (by decide +kernel)

def box26376_15_gram50 : Tree 12 := .split 12 0xba53a395a9b1ba818543814384b354b363b153b1b431b031 1 11 (106754391668768) box26376_15_gram51 box26376_15_gram52
private theorem box26376_15_gram50_checked : box26376_15_gram50.checkToFrom row26376Orientation.signs (fun _ => false) box26376_15_gram49_left = true :=
  Tree.checkToFrom_split_eq box26376_15_gram50_run box26376_15_gram50_left_eq box26376_15_gram50_right_eq box26376_15_gram51_checked box26376_15_gram52_checked

private def box26376_15_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_15_gram49_right.bind (run row26376Orientation.signs 9 0xb26121b0a6b886b1b26121b0b26121b0b031))).map Grid.toRows)
private def box26376_15_gram53_run0 : Option (Grid 12) := box26376_15_gram53_run0Rows.map Grid.ofRows
private theorem box26376_15_gram53_run0_eq : (box26376_15_gram49_right.bind (run row26376Orientation.signs 9 0xb26121b0a6b886b1b26121b0b26121b0b031)) = box26376_15_gram53_run0 := by decide +kernel

private theorem box26376_15_gram53_run : box26376_15_gram49_right.bind (run row26376Orientation.signs 9 0xb26121b0a6b886b1b26121b0b26121b0b031) = box26376_15_gram53_run0 :=
  box26376_15_gram53_run0_eq

private def box26376_15_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_15_gram53_run0 0 0 1 11 (106754391668768) false).map Grid.toRows)
private def box26376_15_gram53_left : Option (Grid 12) := box26376_15_gram53_leftRows.map Grid.ofRows
private theorem box26376_15_gram53_left_eq : splitChild? row26376Orientation.signs box26376_15_gram53_run0 0 0 1 11 (106754391668768) false = box26376_15_gram53_left := by decide +kernel

private def box26376_15_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_15_gram53_run0 0 0 1 11 (106754391668768) true).map Grid.toRows)
private def box26376_15_gram53_right : Option (Grid 12) := box26376_15_gram53_rightRows.map Grid.ofRows
private theorem box26376_15_gram53_right_eq : splitChild? row26376Orientation.signs box26376_15_gram53_run0 0 0 1 11 (106754391668768) true = box26376_15_gram53_right := by decide +kernel

private def box26376_15_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_15_gram53_left.bind (run row26376Orientation.signs 32 0x21a8a297a1b5ba85a9859853925385a285b182a121b08240524042303210a29782b642b632b686b38143a9b192b152b1b26121b0984091405410b210521063b490b485b384b391b380b3b95353b150b1ba81b261b431b03121b0))).map Grid.toRows)
private def box26376_15_gram54_run0 : Option (Grid 12) := box26376_15_gram54_run0Rows.map Grid.ofRows
private theorem box26376_15_gram54_run0_eq : (box26376_15_gram53_left.bind (run row26376Orientation.signs 32 0x21a8a297a1b5ba85a9859853925385a285b182a121b08240524042303210a29782b642b632b686b38143a9b192b152b1b26121b0984091405410b210521063b490b485b384b391b380b3b95353b150b1ba81b261b431b03121b0)) = box26376_15_gram54_run0 := by decide +kernel

private def box26376_15_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_15_gram54_run0.bind (run row26376Orientation.signs 13 0x21a8a297a1b5ba85a9859853925385a285b182a121b082405240))).map Grid.toRows)
private def box26376_15_gram54_run32 : Option (Grid 12) := box26376_15_gram54_run32Rows.map Grid.ofRows
private theorem box26376_15_gram54_run32_eq : (box26376_15_gram54_run0.bind (run row26376Orientation.signs 13 0x21a8a297a1b5ba85a9859853925385a285b182a121b082405240)) = box26376_15_gram54_run32 := by decide +kernel

private theorem box26376_15_gram54_run : box26376_15_gram53_left.bind (run row26376Orientation.signs 45 0x21a8a297a1b5ba85a9859853925385a285b182a121b08240524042303210a29782b642b632b686b38143a9b192b152b1b26121b0984091405410b210521063b490b485b384b391b380b3b95353b150b1ba81b261b431b03121b0) = box26376_15_gram54_run32 :=
  run_from_eq row26376Orientation.signs 32 13 0x21a8a297a1b5ba85a9859853925385a285b182a121b08240524042303210a29782b642b632b686b38143a9b192b152b1b26121b0984091405410b210521063b490b485b384b391b380b3b95353b150b1ba81b261b431b03121b0 box26376_15_gram54_run0_eq (box26376_15_gram54_run32_eq)

def box26376_15_gram54 : Tree 12 := .close 45 0x21a8a297a1b5ba85a9859853925385a285b182a121b08240524042303210a29782b642b632b686b38143a9b192b152b1b26121b0984091405410b210521063b490b485b384b391b380b3b95353b150b1ba81b261b431b03121b0
private theorem box26376_15_gram54_checked : box26376_15_gram54.checkToFrom row26376Orientation.signs (fun _ => false) box26376_15_gram53_left = true :=
  Tree.checkToFrom_close_eq box26376_15_gram54_run (by decide +kernel)

private def box26376_15_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_15_gram53_right.bind (run row26376Orientation.signs 32 0x321032b921a892a7a29782b6a16592b3a972a9b1ba81a681a281b261a621862121b03210a29782b6a1659253a9b152b132b182a1a681b2615261a62121b03210a29765b392b391b3b9538143a9b1b26121b0321061b593b463b484b391b3b95363b153b1b2618261b431b03121b0))).map Grid.toRows)
private def box26376_15_gram55_run0 : Option (Grid 12) := box26376_15_gram55_run0Rows.map Grid.ofRows
private theorem box26376_15_gram55_run0_eq : (box26376_15_gram53_right.bind (run row26376Orientation.signs 32 0x321032b921a892a7a29782b6a16592b3a972a9b1ba81a681a281b261a621862121b03210a29782b6a1659253a9b152b132b182a1a681b2615261a62121b03210a29765b392b391b3b9538143a9b1b26121b0321061b593b463b484b391b3b95363b153b1b2618261b431b03121b0)) = box26376_15_gram55_run0 := by decide +kernel

private def box26376_15_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_15_gram55_run0.bind (run row26376Orientation.signs 23 0x321032b921a892a7a29782b6a16592b3a972a9b1ba81a681a281b261a621862121b03210a29782b6a1659253a9b1))).map Grid.toRows)
private def box26376_15_gram55_run32 : Option (Grid 12) := box26376_15_gram55_run32Rows.map Grid.ofRows
private theorem box26376_15_gram55_run32_eq : (box26376_15_gram55_run0.bind (run row26376Orientation.signs 23 0x321032b921a892a7a29782b6a16592b3a972a9b1ba81a681a281b261a621862121b03210a29782b6a1659253a9b1)) = box26376_15_gram55_run32 := by decide +kernel

private theorem box26376_15_gram55_run : box26376_15_gram53_right.bind (run row26376Orientation.signs 55 0x321032b921a892a7a29782b6a16592b3a972a9b1ba81a681a281b261a621862121b03210a29782b6a1659253a9b152b132b182a1a681b2615261a62121b03210a29765b392b391b3b9538143a9b1b26121b0321061b593b463b484b391b3b95363b153b1b2618261b431b03121b0) = box26376_15_gram55_run32 :=
  run_from_eq row26376Orientation.signs 32 23 0x321032b921a892a7a29782b6a16592b3a972a9b1ba81a681a281b261a621862121b03210a29782b6a1659253a9b152b132b182a1a681b2615261a62121b03210a29765b392b391b3b9538143a9b1b26121b0321061b593b463b484b391b3b95363b153b1b2618261b431b03121b0 box26376_15_gram55_run0_eq (box26376_15_gram55_run32_eq)

def box26376_15_gram55 : Tree 12 := .close 55 0x321032b921a892a7a29782b6a16592b3a972a9b1ba81a681a281b261a621862121b03210a29782b6a1659253a9b152b132b182a1a681b2615261a62121b03210a29765b392b391b3b9538143a9b1b26121b0321061b593b463b484b391b3b95363b153b1b2618261b431b03121b0
private theorem box26376_15_gram55_checked : box26376_15_gram55.checkToFrom row26376Orientation.signs (fun _ => false) box26376_15_gram53_right = true :=
  Tree.checkToFrom_close_eq box26376_15_gram55_run (by decide +kernel)

def box26376_15_gram53 : Tree 12 := .split 9 0xb26121b0a6b886b1b26121b0b26121b0b031 1 11 (106754391668768) box26376_15_gram54 box26376_15_gram55
private theorem box26376_15_gram53_checked : box26376_15_gram53.checkToFrom row26376Orientation.signs (fun _ => false) box26376_15_gram49_right = true :=
  Tree.checkToFrom_split_eq box26376_15_gram53_run box26376_15_gram53_left_eq box26376_15_gram53_right_eq box26376_15_gram54_checked box26376_15_gram55_checked

def box26376_15_gram49 : Tree 12 := .split 1 0x61b5 3 11 (-39189171343597) box26376_15_gram50 box26376_15_gram53
private theorem box26376_15_gram49_checked : box26376_15_gram49.checkToFrom row26376Orientation.signs (fun _ => false) box26376_15_gram45_right = true :=
  Tree.checkToFrom_split_eq box26376_15_gram49_run box26376_15_gram49_left_eq box26376_15_gram49_right_eq box26376_15_gram50_checked box26376_15_gram53_checked

def box26376_15_gram45 : Tree 12 := .split 0 0x0 1 11 (100704258570477) box26376_15_gram46 box26376_15_gram49
theorem box26376_15_gram45_checked : box26376_15_gram45.checkToFrom row26376Orientation.signs (fun _ => false) box26376_15_gram33_right = true :=
  Tree.checkToFrom_split_eq box26376_15_gram45_run box26376_15_gram45_left_eq box26376_15_gram45_right_eq box26376_15_gram46_checked box26376_15_gram49_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
