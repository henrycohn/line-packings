module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26376Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26376Box09.Bounds

/-! # Gram checks for row 26376 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box26376_9_gram16_run : box26376_9_gram10_right.bind (run row26376Orientation.signs 0 0x0) = box26376_9_gram10_right :=
  run_from_zero row26376Orientation.signs 0 box26376_9_gram10_right

private def box26376_9_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_9_gram10_right 0 0 1 11 (112109633689936) false).map Grid.toRows)
private def box26376_9_gram16_left : Option (Grid 12) := box26376_9_gram16_leftRows.map Grid.ofRows
private theorem box26376_9_gram16_left_eq : splitChild? row26376Orientation.signs box26376_9_gram10_right 0 0 1 11 (112109633689936) false = box26376_9_gram16_left := by decide +kernel

private def box26376_9_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_9_gram10_right 0 0 1 11 (112109633689936) true).map Grid.toRows)
private def box26376_9_gram16_right : Option (Grid 12) := box26376_9_gram16_rightRows.map Grid.ofRows
private theorem box26376_9_gram16_right_eq : splitChild? row26376Orientation.signs box26376_9_gram10_right 0 0 1 11 (112109633689936) true = box26376_9_gram16_right := by decide +kernel

private def box26376_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_9_gram16_left.bind (run row26376Orientation.signs 3 0xa6b565b1ba81))).map Grid.toRows)
private def box26376_9_gram17_run0 : Option (Grid 12) := box26376_9_gram17_run0Rows.map Grid.ofRows
private theorem box26376_9_gram17_run0_eq : (box26376_9_gram16_left.bind (run row26376Orientation.signs 3 0xa6b565b1ba81)) = box26376_9_gram17_run0 := by decide +kernel

private theorem box26376_9_gram17_run : box26376_9_gram16_left.bind (run row26376Orientation.signs 3 0xa6b565b1ba81) = box26376_9_gram17_run0 :=
  box26376_9_gram17_run0_eq

private def box26376_9_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_9_gram17_run0 0 0 3 11 (-43467142996552) false).map Grid.toRows)
private def box26376_9_gram17_left : Option (Grid 12) := box26376_9_gram17_leftRows.map Grid.ofRows
private theorem box26376_9_gram17_left_eq : splitChild? row26376Orientation.signs box26376_9_gram17_run0 0 0 3 11 (-43467142996552) false = box26376_9_gram17_left := by decide +kernel

private def box26376_9_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_9_gram17_run0 0 0 3 11 (-43467142996552) true).map Grid.toRows)
private def box26376_9_gram17_right : Option (Grid 12) := box26376_9_gram17_rightRows.map Grid.ofRows
private theorem box26376_9_gram17_right_eq : splitChild? row26376Orientation.signs box26376_9_gram17_run0 0 0 3 11 (-43467142996552) true = box26376_9_gram17_right := by decide +kernel

private def box26376_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_9_gram17_left.bind (run row26376Orientation.signs 26 0xba83a3b8a395ba53a9b1a395ba83ba53a9b1a3b8a395ba83ba53a9b1a395ba83a9b1a3b8ba83ba53a3b8a395a9b191b3b95353b1))).map Grid.toRows)
private def box26376_9_gram18_run0 : Option (Grid 12) := box26376_9_gram18_run0Rows.map Grid.ofRows
private theorem box26376_9_gram18_run0_eq : (box26376_9_gram17_left.bind (run row26376Orientation.signs 26 0xba83a3b8a395ba53a9b1a395ba83ba53a9b1a3b8a395ba83ba53a9b1a395ba83a9b1a3b8ba83ba53a3b8a395a9b191b3b95353b1)) = box26376_9_gram18_run0 := by decide +kernel

private theorem box26376_9_gram18_run : box26376_9_gram17_left.bind (run row26376Orientation.signs 26 0xba83a3b8a395ba53a9b1a395ba83ba53a9b1a3b8a395ba83ba53a9b1a395ba83a9b1a3b8ba83ba53a3b8a395a9b191b3b95353b1) = box26376_9_gram18_run0 :=
  box26376_9_gram18_run0_eq

private def box26376_9_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_9_gram18_run0 0 0 1 11 (98837471503927) false).map Grid.toRows)
private def box26376_9_gram18_left : Option (Grid 12) := box26376_9_gram18_leftRows.map Grid.ofRows
private theorem box26376_9_gram18_left_eq : splitChild? row26376Orientation.signs box26376_9_gram18_run0 0 0 1 11 (98837471503927) false = box26376_9_gram18_left := by decide +kernel

private def box26376_9_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_9_gram18_run0 0 0 1 11 (98837471503927) true).map Grid.toRows)
private def box26376_9_gram18_right : Option (Grid 12) := box26376_9_gram18_rightRows.map Grid.ofRows
private theorem box26376_9_gram18_right_eq : splitChild? row26376Orientation.signs box26376_9_gram18_run0 0 0 1 11 (98837471503927) true = box26376_9_gram18_right := by decide +kernel

private def box26376_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_9_gram18_left.bind (run row26376Orientation.signs 32 0x3240423042b632b6b2933290321092a792b1b261a26121b0b26121b0a297a9b1a681b261904121b091a5a9b386b1b261a651a1b5619496b3ba539653ba8121b0a39563b491b381b3b95353b1b431b031))).map Grid.toRows)
private def box26376_9_gram19_run0 : Option (Grid 12) := box26376_9_gram19_run0Rows.map Grid.ofRows
private theorem box26376_9_gram19_run0_eq : (box26376_9_gram18_left.bind (run row26376Orientation.signs 32 0x3240423042b632b6b2933290321092a792b1b261a26121b0b26121b0a297a9b1a681b261904121b091a5a9b386b1b261a651a1b5619496b3ba539653ba8121b0a39563b491b381b3b95353b1b431b031)) = box26376_9_gram19_run0 := by decide +kernel

private def box26376_9_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_9_gram19_run0.bind (run row26376Orientation.signs 8 0x3240423042b632b6b2933290321092a7))).map Grid.toRows)
private def box26376_9_gram19_run32 : Option (Grid 12) := box26376_9_gram19_run32Rows.map Grid.ofRows
private theorem box26376_9_gram19_run32_eq : (box26376_9_gram19_run0.bind (run row26376Orientation.signs 8 0x3240423042b632b6b2933290321092a7)) = box26376_9_gram19_run32 := by decide +kernel

private theorem box26376_9_gram19_run : box26376_9_gram18_left.bind (run row26376Orientation.signs 40 0x3240423042b632b6b2933290321092a792b1b261a26121b0b26121b0a297a9b1a681b261904121b091a5a9b386b1b261a651a1b5619496b3ba539653ba8121b0a39563b491b381b3b95353b1b431b031) = box26376_9_gram19_run32 :=
  run_from_eq row26376Orientation.signs 32 8 0x3240423042b632b6b2933290321092a792b1b261a26121b0b26121b0a297a9b1a681b261904121b091a5a9b386b1b261a651a1b5619496b3ba539653ba8121b0a39563b491b381b3b95353b1b431b031 box26376_9_gram19_run0_eq (box26376_9_gram19_run32_eq)

def box26376_9_gram19 : Tree 12 := .close 40 0x3240423042b632b6b2933290321092a792b1b261a26121b0b26121b0a297a9b1a681b261904121b091a5a9b386b1b261a651a1b5619496b3ba539653ba8121b0a39563b491b381b3b95353b1b431b031
private theorem box26376_9_gram19_checked : box26376_9_gram19.checkToFrom row26376Orientation.signs (fun _ => false) box26376_9_gram18_left = true :=
  Tree.checkToFrom_close_eq box26376_9_gram19_run (by decide +kernel)

private def box26376_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_9_gram18_right.bind (run row26376Orientation.signs 26 0x98b192a7a9b3ba83985386b185b1321085baa3b8a297a9b381b3ba83a083ba53814321b061b5a39584b3b953a9b153b1b431b031))).map Grid.toRows)
private def box26376_9_gram20_run0 : Option (Grid 12) := box26376_9_gram20_run0Rows.map Grid.ofRows
private theorem box26376_9_gram20_run0_eq : (box26376_9_gram18_right.bind (run row26376Orientation.signs 26 0x98b192a7a9b3ba83985386b185b1321085baa3b8a297a9b381b3ba83a083ba53814321b061b5a39584b3b953a9b153b1b431b031)) = box26376_9_gram20_run0 := by decide +kernel

private theorem box26376_9_gram20_run : box26376_9_gram18_right.bind (run row26376Orientation.signs 26 0x98b192a7a9b3ba83985386b185b1321085baa3b8a297a9b381b3ba83a083ba53814321b061b5a39584b3b953a9b153b1b431b031) = box26376_9_gram20_run0 :=
  box26376_9_gram20_run0_eq

private def box26376_9_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_9_gram20_run0 0 0 3 11 (-53542011063871) false).map Grid.toRows)
private def box26376_9_gram20_left : Option (Grid 12) := box26376_9_gram20_leftRows.map Grid.ofRows
private theorem box26376_9_gram20_left_eq : splitChild? row26376Orientation.signs box26376_9_gram20_run0 0 0 3 11 (-53542011063871) false = box26376_9_gram20_left := by decide +kernel

private def box26376_9_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_9_gram20_run0 0 0 3 11 (-53542011063871) true).map Grid.toRows)
private def box26376_9_gram20_right : Option (Grid 12) := box26376_9_gram20_rightRows.map Grid.ofRows
private theorem box26376_9_gram20_right_eq : splitChild? row26376Orientation.signs box26376_9_gram20_run0 0 0 3 11 (-53542011063871) true = box26376_9_gram20_right := by decide +kernel

private def box26376_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_9_gram20_left.bind (run row26376Orientation.signs 32 0x932092a7a297908732b663947094a9b398b396b3b293ba83905390438043706287a176a1a26192b03290325093ba87b974b971b9b7a9a9b8a3b8b79892a7a297a1b5b9a5b7a571a563946094a9b398b3a6b396b384935293ba83ba53b953a6539053914390435261904121b075a9a9b8a3b893b892a7a29798a5a39563b4a9b398b385b384b381b3ba83ba53b95363b153b150b1b431b031))).map Grid.toRows)
private def box26376_9_gram21_run0 : Option (Grid 12) := box26376_9_gram21_run0Rows.map Grid.ofRows
private theorem box26376_9_gram21_run0_eq : (box26376_9_gram20_left.bind (run row26376Orientation.signs 32 0x932092a7a297908732b663947094a9b398b396b3b293ba83905390438043706287a176a1a26192b03290325093ba87b974b971b9b7a9a9b8a3b8b79892a7a297a1b5b9a5b7a571a563946094a9b398b3a6b396b384935293ba83ba53b953a6539053914390435261904121b075a9a9b8a3b893b892a7a29798a5a39563b4a9b398b385b384b381b3ba83ba53b95363b153b150b1b431b031)) = box26376_9_gram21_run0 := by decide +kernel

private def box26376_9_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_9_gram21_run0.bind (run row26376Orientation.signs 32 0x932092a7a297908732b663947094a9b398b396b3b293ba83905390438043706287a176a1a26192b03290325093ba87b974b971b9b7a9a9b8a3b8b79892a7a297a1b5b9a5b7a571a563946094a9b398b3a6b396b384935293))).map Grid.toRows)
private def box26376_9_gram21_run32 : Option (Grid 12) := box26376_9_gram21_run32Rows.map Grid.ofRows
private theorem box26376_9_gram21_run32_eq : (box26376_9_gram21_run0.bind (run row26376Orientation.signs 32 0x932092a7a297908732b663947094a9b398b396b3b293ba83905390438043706287a176a1a26192b03290325093ba87b974b971b9b7a9a9b8a3b8b79892a7a297a1b5b9a5b7a571a563946094a9b398b3a6b396b384935293)) = box26376_9_gram21_run32 := by decide +kernel

private def box26376_9_gram21_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_9_gram21_run32.bind (run row26376Orientation.signs 12 0x932092a7a297908732b663947094a9b398b396b3b293ba83))).map Grid.toRows)
private def box26376_9_gram21_run64 : Option (Grid 12) := box26376_9_gram21_run64Rows.map Grid.ofRows
private theorem box26376_9_gram21_run64_eq : (box26376_9_gram21_run32.bind (run row26376Orientation.signs 12 0x932092a7a297908732b663947094a9b398b396b3b293ba83)) = box26376_9_gram21_run64 := by decide +kernel

private theorem box26376_9_gram21_run : box26376_9_gram20_left.bind (run row26376Orientation.signs 76 0x932092a7a297908732b663947094a9b398b396b3b293ba83905390438043706287a176a1a26192b03290325093ba87b974b971b9b7a9a9b8a3b8b79892a7a297a1b5b9a5b7a571a563946094a9b398b3a6b396b384935293ba83ba53b953a6539053914390435261904121b075a9a9b8a3b893b892a7a29798a5a39563b4a9b398b385b384b381b3ba83ba53b95363b153b150b1b431b031) = box26376_9_gram21_run64 :=
  run_from_eq row26376Orientation.signs 32 44 0x932092a7a297908732b663947094a9b398b396b3b293ba83905390438043706287a176a1a26192b03290325093ba87b974b971b9b7a9a9b8a3b8b79892a7a297a1b5b9a5b7a571a563946094a9b398b3a6b396b384935293ba83ba53b953a6539053914390435261904121b075a9a9b8a3b893b892a7a29798a5a39563b4a9b398b385b384b381b3ba83ba53b95363b153b150b1b431b031 box26376_9_gram21_run0_eq (run_from_eq row26376Orientation.signs 32 12 0x932092a7a297908732b663947094a9b398b396b3b293ba83905390438043706287a176a1a26192b03290325093ba87b974b971b9b7a9a9b8a3b8b79892a7a297a1b5b9a5b7a571a563946094a9b398b3a6b396b384935293 box26376_9_gram21_run32_eq (box26376_9_gram21_run64_eq))

def box26376_9_gram21 : Tree 12 := .close 76 0x932092a7a297908732b663947094a9b398b396b3b293ba83905390438043706287a176a1a26192b03290325093ba87b974b971b9b7a9a9b8a3b8b79892a7a297a1b5b9a5b7a571a563946094a9b398b3a6b396b384935293ba83ba53b953a6539053914390435261904121b075a9a9b8a3b893b892a7a29798a5a39563b4a9b398b385b384b381b3ba83ba53b95363b153b150b1b431b031
private theorem box26376_9_gram21_checked : box26376_9_gram21.checkToFrom row26376Orientation.signs (fun _ => false) box26376_9_gram20_left = true :=
  Tree.checkToFrom_close_eq box26376_9_gram21_run (by decide +kernel)

private def box26376_9_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_9_gram20_right.bind (run row26376Orientation.signs 32 0x321032b9219892a7a2819281b261826121b082a0a9b8a29798b386b3804392b1a0b1ba81b26121b082b6a1b598a563b4a9b385b384b391b381b3ba83b95353b1b431b031))).map Grid.toRows)
private def box26376_9_gram22_run0 : Option (Grid 12) := box26376_9_gram22_run0Rows.map Grid.ofRows
private theorem box26376_9_gram22_run0_eq : (box26376_9_gram20_right.bind (run row26376Orientation.signs 32 0x321032b9219892a7a2819281b261826121b082a0a9b8a29798b386b3804392b1a0b1ba81b26121b082b6a1b598a563b4a9b385b384b391b381b3ba83b95353b1b431b031)) = box26376_9_gram22_run0 := by decide +kernel

private def box26376_9_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_9_gram22_run0.bind (run row26376Orientation.signs 2 0x321032b9))).map Grid.toRows)
private def box26376_9_gram22_run32 : Option (Grid 12) := box26376_9_gram22_run32Rows.map Grid.ofRows
private theorem box26376_9_gram22_run32_eq : (box26376_9_gram22_run0.bind (run row26376Orientation.signs 2 0x321032b9)) = box26376_9_gram22_run32 := by decide +kernel

private theorem box26376_9_gram22_run : box26376_9_gram20_right.bind (run row26376Orientation.signs 34 0x321032b9219892a7a2819281b261826121b082a0a9b8a29798b386b3804392b1a0b1ba81b26121b082b6a1b598a563b4a9b385b384b391b381b3ba83b95353b1b431b031) = box26376_9_gram22_run32 :=
  run_from_eq row26376Orientation.signs 32 2 0x321032b9219892a7a2819281b261826121b082a0a9b8a29798b386b3804392b1a0b1ba81b26121b082b6a1b598a563b4a9b385b384b391b381b3ba83b95353b1b431b031 box26376_9_gram22_run0_eq (box26376_9_gram22_run32_eq)

def box26376_9_gram22 : Tree 12 := .close 34 0x321032b9219892a7a2819281b261826121b082a0a9b8a29798b386b3804392b1a0b1ba81b26121b082b6a1b598a563b4a9b385b384b391b381b3ba83b95353b1b431b031
private theorem box26376_9_gram22_checked : box26376_9_gram22.checkToFrom row26376Orientation.signs (fun _ => false) box26376_9_gram20_right = true :=
  Tree.checkToFrom_close_eq box26376_9_gram22_run (by decide +kernel)

def box26376_9_gram20 : Tree 12 := .split 26 0x98b192a7a9b3ba83985386b185b1321085baa3b8a297a9b381b3ba83a083ba53814321b061b5a39584b3b953a9b153b1b431b031 3 11 (-53542011063871) box26376_9_gram21 box26376_9_gram22
private theorem box26376_9_gram20_checked : box26376_9_gram20.checkToFrom row26376Orientation.signs (fun _ => false) box26376_9_gram18_right = true :=
  Tree.checkToFrom_split_eq box26376_9_gram20_run box26376_9_gram20_left_eq box26376_9_gram20_right_eq box26376_9_gram21_checked box26376_9_gram22_checked

def box26376_9_gram18 : Tree 12 := .split 26 0xba83a3b8a395ba53a9b1a395ba83ba53a9b1a3b8a395ba83ba53a9b1a395ba83a9b1a3b8ba83ba53a3b8a395a9b191b3b95353b1 1 11 (98837471503927) box26376_9_gram19 box26376_9_gram20
private theorem box26376_9_gram18_checked : box26376_9_gram18.checkToFrom row26376Orientation.signs (fun _ => false) box26376_9_gram17_left = true :=
  Tree.checkToFrom_split_eq box26376_9_gram18_run box26376_9_gram18_left_eq box26376_9_gram18_right_eq box26376_9_gram19_checked box26376_9_gram20_checked

private def box26376_9_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_9_gram17_right.bind (run row26376Orientation.signs 3 0x63b4b431b031))).map Grid.toRows)
private def box26376_9_gram23_run0 : Option (Grid 12) := box26376_9_gram23_run0Rows.map Grid.ofRows
private theorem box26376_9_gram23_run0_eq : (box26376_9_gram17_right.bind (run row26376Orientation.signs 3 0x63b4b431b031)) = box26376_9_gram23_run0 := by decide +kernel

private theorem box26376_9_gram23_run : box26376_9_gram17_right.bind (run row26376Orientation.signs 3 0x63b4b431b031) = box26376_9_gram23_run0 :=
  box26376_9_gram23_run0_eq

private def box26376_9_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_9_gram23_run0 0 0 1 11 (98837471503927) false).map Grid.toRows)
private def box26376_9_gram23_left : Option (Grid 12) := box26376_9_gram23_leftRows.map Grid.ofRows
private theorem box26376_9_gram23_left_eq : splitChild? row26376Orientation.signs box26376_9_gram23_run0 0 0 1 11 (98837471503927) false = box26376_9_gram23_left := by decide +kernel

private def box26376_9_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_9_gram23_run0 0 0 1 11 (98837471503927) true).map Grid.toRows)
private def box26376_9_gram23_right : Option (Grid 12) := box26376_9_gram23_rightRows.map Grid.ofRows
private theorem box26376_9_gram23_right_eq : splitChild? row26376Orientation.signs box26376_9_gram23_run0 0 0 1 11 (98837471503927) true = box26376_9_gram23_right := by decide +kernel

private def box26376_9_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_9_gram23_left.bind (run row26376Orientation.signs 32 0x8042803282b182a1b2613240214042303210a29782b642b632b663b4a9b192b1b261b4902130b210321032b663b490b4619496b391b3b95386b163b153b1ba81b431b03121b0b210))).map Grid.toRows)
private def box26376_9_gram24_run0 : Option (Grid 12) := box26376_9_gram24_run0Rows.map Grid.ofRows
private theorem box26376_9_gram24_run0_eq : (box26376_9_gram23_left.bind (run row26376Orientation.signs 32 0x8042803282b182a1b2613240214042303210a29782b642b632b663b4a9b192b1b261b4902130b210321032b663b490b4619496b391b3b95386b163b153b1ba81b431b03121b0b210)) = box26376_9_gram24_run0 := by decide +kernel

private def box26376_9_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_9_gram24_run0.bind (run row26376Orientation.signs 4 0x8042803282b182a1))).map Grid.toRows)
private def box26376_9_gram24_run32 : Option (Grid 12) := box26376_9_gram24_run32Rows.map Grid.ofRows
private theorem box26376_9_gram24_run32_eq : (box26376_9_gram24_run0.bind (run row26376Orientation.signs 4 0x8042803282b182a1)) = box26376_9_gram24_run32 := by decide +kernel

private theorem box26376_9_gram24_run : box26376_9_gram23_left.bind (run row26376Orientation.signs 36 0x8042803282b182a1b2613240214042303210a29782b642b632b663b4a9b192b1b261b4902130b210321032b663b490b4619496b391b3b95386b163b153b1ba81b431b03121b0b210) = box26376_9_gram24_run32 :=
  run_from_eq row26376Orientation.signs 32 4 0x8042803282b182a1b2613240214042303210a29782b642b632b663b4a9b192b1b261b4902130b210321032b663b490b4619496b391b3b95386b163b153b1ba81b431b03121b0b210 box26376_9_gram24_run0_eq (box26376_9_gram24_run32_eq)

def box26376_9_gram24 : Tree 12 := .close 36 0x8042803282b182a1b2613240214042303210a29782b642b632b663b4a9b192b1b261b4902130b210321032b663b490b4619496b391b3b95386b163b153b1ba81b431b03121b0b210
private theorem box26376_9_gram24_checked : box26376_9_gram24.checkToFrom row26376Orientation.signs (fun _ => false) box26376_9_gram23_left = true :=
  Tree.checkToFrom_close_eq box26376_9_gram24_run (by decide +kernel)

private def box26376_9_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_9_gram23_right.bind (run row26376Orientation.signs 21 0xa29792b1b26121b0b26121b082b3b26121b03210a9b1b26121b0b21061b563b491b3b95353b1b431b031))).map Grid.toRows)
private def box26376_9_gram25_run0 : Option (Grid 12) := box26376_9_gram25_run0Rows.map Grid.ofRows
private theorem box26376_9_gram25_run0_eq : (box26376_9_gram23_right.bind (run row26376Orientation.signs 21 0xa29792b1b26121b0b26121b082b3b26121b03210a9b1b26121b0b21061b563b491b3b95353b1b431b031)) = box26376_9_gram25_run0 := by decide +kernel

private theorem box26376_9_gram25_run : box26376_9_gram23_right.bind (run row26376Orientation.signs 21 0xa29792b1b26121b0b26121b082b3b26121b03210a9b1b26121b0b21061b563b491b3b95353b1b431b031) = box26376_9_gram25_run0 :=
  box26376_9_gram25_run0_eq

private def box26376_9_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_9_gram25_run0 0 0 3 11 (-33392274929233) false).map Grid.toRows)
private def box26376_9_gram25_left : Option (Grid 12) := box26376_9_gram25_leftRows.map Grid.ofRows
private theorem box26376_9_gram25_left_eq : splitChild? row26376Orientation.signs box26376_9_gram25_run0 0 0 3 11 (-33392274929233) false = box26376_9_gram25_left := by decide +kernel

private def box26376_9_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_9_gram25_run0 0 0 3 11 (-33392274929233) true).map Grid.toRows)
private def box26376_9_gram25_right : Option (Grid 12) := box26376_9_gram25_rightRows.map Grid.ofRows
private theorem box26376_9_gram25_right_eq : splitChild? row26376Orientation.signs box26376_9_gram25_run0 0 0 3 11 (-33392274929233) true = box26376_9_gram25_right := by decide +kernel

private def box26376_9_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_9_gram25_left.bind (run row26376Orientation.signs 30 0x321032b921b9b29892a798a5a9b198b185b182a1ba81a2818561b261826121b082b6986496b386b385b365b384b381b3b95353b182a1b261b03121b0))).map Grid.toRows)
private def box26376_9_gram26_run0 : Option (Grid 12) := box26376_9_gram26_run0Rows.map Grid.ofRows
private theorem box26376_9_gram26_run0_eq : (box26376_9_gram25_left.bind (run row26376Orientation.signs 30 0x321032b921b9b29892a798a5a9b198b185b182a1ba81a2818561b261826121b082b6986496b386b385b365b384b381b3b95353b182a1b261b03121b0)) = box26376_9_gram26_run0 := by decide +kernel

private theorem box26376_9_gram26_run : box26376_9_gram25_left.bind (run row26376Orientation.signs 30 0x321032b921b9b29892a798a5a9b198b185b182a1ba81a2818561b261826121b082b6986496b386b385b365b384b381b3b95353b182a1b261b03121b0) = box26376_9_gram26_run0 :=
  box26376_9_gram26_run0_eq

def box26376_9_gram26 : Tree 12 := .close 30 0x321032b921b9b29892a798a5a9b198b185b182a1ba81a2818561b261826121b082b6986496b386b385b365b384b381b3b95353b182a1b261b03121b0
private theorem box26376_9_gram26_checked : box26376_9_gram26.checkToFrom row26376Orientation.signs (fun _ => false) box26376_9_gram25_left = true :=
  Tree.checkToFrom_close_eq box26376_9_gram26_run (by decide +kernel)

private def box26376_9_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_9_gram25_right.bind (run row26376Orientation.signs 31 0xa821218082404230a29782b642b632b692b3b95381438043a9b182a1b2612130b2103210a29732b693b463b486b384b392b391b380b3b95353b1b431b031))).map Grid.toRows)
private def box26376_9_gram27_run0 : Option (Grid 12) := box26376_9_gram27_run0Rows.map Grid.ofRows
private theorem box26376_9_gram27_run0_eq : (box26376_9_gram25_right.bind (run row26376Orientation.signs 31 0xa821218082404230a29782b642b632b692b3b95381438043a9b182a1b2612130b2103210a29732b693b463b486b384b392b391b380b3b95353b1b431b031)) = box26376_9_gram27_run0 := by decide +kernel

private theorem box26376_9_gram27_run : box26376_9_gram25_right.bind (run row26376Orientation.signs 31 0xa821218082404230a29782b642b632b692b3b95381438043a9b182a1b2612130b2103210a29732b693b463b486b384b392b391b380b3b95353b1b431b031) = box26376_9_gram27_run0 :=
  box26376_9_gram27_run0_eq

def box26376_9_gram27 : Tree 12 := .close 31 0xa821218082404230a29782b642b632b692b3b95381438043a9b182a1b2612130b2103210a29732b693b463b486b384b392b391b380b3b95353b1b431b031
private theorem box26376_9_gram27_checked : box26376_9_gram27.checkToFrom row26376Orientation.signs (fun _ => false) box26376_9_gram25_right = true :=
  Tree.checkToFrom_close_eq box26376_9_gram27_run (by decide +kernel)

def box26376_9_gram25 : Tree 12 := .split 21 0xa29792b1b26121b0b26121b082b3b26121b03210a9b1b26121b0b21061b563b491b3b95353b1b431b031 3 11 (-33392274929233) box26376_9_gram26 box26376_9_gram27
private theorem box26376_9_gram25_checked : box26376_9_gram25.checkToFrom row26376Orientation.signs (fun _ => false) box26376_9_gram23_right = true :=
  Tree.checkToFrom_split_eq box26376_9_gram25_run box26376_9_gram25_left_eq box26376_9_gram25_right_eq box26376_9_gram26_checked box26376_9_gram27_checked

def box26376_9_gram23 : Tree 12 := .split 3 0x63b4b431b031 1 11 (98837471503927) box26376_9_gram24 box26376_9_gram25
private theorem box26376_9_gram23_checked : box26376_9_gram23.checkToFrom row26376Orientation.signs (fun _ => false) box26376_9_gram17_right = true :=
  Tree.checkToFrom_split_eq box26376_9_gram23_run box26376_9_gram23_left_eq box26376_9_gram23_right_eq box26376_9_gram24_checked box26376_9_gram25_checked

def box26376_9_gram17 : Tree 12 := .split 3 0xa6b565b1ba81 3 11 (-43467142996552) box26376_9_gram18 box26376_9_gram23
private theorem box26376_9_gram17_checked : box26376_9_gram17.checkToFrom row26376Orientation.signs (fun _ => false) box26376_9_gram16_left = true :=
  Tree.checkToFrom_split_eq box26376_9_gram17_run box26376_9_gram17_left_eq box26376_9_gram17_right_eq box26376_9_gram18_checked box26376_9_gram23_checked

private def box26376_9_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_9_gram16_right.bind (run row26376Orientation.signs 18 0x65b1b16565b1b16565b1a6b882b661b5a0b5b16591b4b04386b165b150b1ba81b431b031))).map Grid.toRows)
private def box26376_9_gram28_run0 : Option (Grid 12) := box26376_9_gram28_run0Rows.map Grid.ofRows
private theorem box26376_9_gram28_run0_eq : (box26376_9_gram16_right.bind (run row26376Orientation.signs 18 0x65b1b16565b1b16565b1a6b882b661b5a0b5b16591b4b04386b165b150b1ba81b431b031)) = box26376_9_gram28_run0 := by decide +kernel

private theorem box26376_9_gram28_run : box26376_9_gram16_right.bind (run row26376Orientation.signs 18 0x65b1b16565b1b16565b1a6b882b661b5a0b5b16591b4b04386b165b150b1ba81b431b031) = box26376_9_gram28_run0 :=
  box26376_9_gram28_run0_eq

private def box26376_9_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_9_gram28_run0 0 0 3 11 (-43467142996552) false).map Grid.toRows)
private def box26376_9_gram28_left : Option (Grid 12) := box26376_9_gram28_leftRows.map Grid.ofRows
private theorem box26376_9_gram28_left_eq : splitChild? row26376Orientation.signs box26376_9_gram28_run0 0 0 3 11 (-43467142996552) false = box26376_9_gram28_left := by decide +kernel

private def box26376_9_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_9_gram28_run0 0 0 3 11 (-43467142996552) true).map Grid.toRows)
private def box26376_9_gram28_right : Option (Grid 12) := box26376_9_gram28_rightRows.map Grid.ofRows
private theorem box26376_9_gram28_right_eq : splitChild? row26376Orientation.signs box26376_9_gram28_run0 0 0 3 11 (-43467142996552) true = box26376_9_gram28_right := by decide +kernel

private def box26376_9_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_9_gram28_left.bind (run row26376Orientation.signs 6 0x32105261a395a9b3a3b853b1))).map Grid.toRows)
private def box26376_9_gram29_run0 : Option (Grid 12) := box26376_9_gram29_run0Rows.map Grid.ofRows
private theorem box26376_9_gram29_run0_eq : (box26376_9_gram28_left.bind (run row26376Orientation.signs 6 0x32105261a395a9b3a3b853b1)) = box26376_9_gram29_run0 := by decide +kernel

private theorem box26376_9_gram29_run : box26376_9_gram28_left.bind (run row26376Orientation.signs 6 0x32105261a395a9b3a3b853b1) = box26376_9_gram29_run0 :=
  box26376_9_gram29_run0_eq

private def box26376_9_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_9_gram29_run0 0 0 3 11 (-53542011063871) false).map Grid.toRows)
private def box26376_9_gram29_left : Option (Grid 12) := box26376_9_gram29_leftRows.map Grid.ofRows
private theorem box26376_9_gram29_left_eq : splitChild? row26376Orientation.signs box26376_9_gram29_run0 0 0 3 11 (-53542011063871) false = box26376_9_gram29_left := by decide +kernel

private def box26376_9_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_9_gram29_run0 0 0 3 11 (-53542011063871) true).map Grid.toRows)
private def box26376_9_gram29_right : Option (Grid 12) := box26376_9_gram29_rightRows.map Grid.ofRows
private theorem box26376_9_gram29_right_eq : splitChild? row26376Orientation.signs box26376_9_gram29_run0 0 0 3 11 (-53542011063871) true = box26376_9_gram29_right := by decide +kernel

private def box26376_9_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_9_gram29_left.bind (run row26376Orientation.signs 32 0x312032b992a7a29721a6a6b5b9a5a9b3ba83ba539253a2615261a6213250213092a7a297a6b5b9a5a3955293ba839253a681526153415041549032502130a9b8a3b85293ba5390439041325092a7a297a3955293914391ba93b892a7a297a1b5b9a598a5a9b398b385b3ba838561526198412160325092a7a297a395a9b381b3ba83814350b16031a3b8a3959864a9b384b354b391b3ba83b953b04363b153b1b431))).map Grid.toRows)
private def box26376_9_gram30_run0 : Option (Grid 12) := box26376_9_gram30_run0Rows.map Grid.ofRows
private theorem box26376_9_gram30_run0_eq : (box26376_9_gram29_left.bind (run row26376Orientation.signs 32 0x312032b992a7a29721a6a6b5b9a5a9b3ba83ba539253a2615261a6213250213092a7a297a6b5b9a5a3955293ba839253a681526153415041549032502130a9b8a3b85293ba5390439041325092a7a297a3955293914391ba93b892a7a297a1b5b9a598a5a9b398b385b3ba838561526198412160325092a7a297a395a9b381b3ba83814350b16031a3b8a3959864a9b384b354b391b3ba83b953b04363b153b1b431)) = box26376_9_gram30_run0 := by decide +kernel

private def box26376_9_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_9_gram30_run0.bind (run row26376Orientation.signs 32 0x312032b992a7a29721a6a6b5b9a5a9b3ba83ba539253a2615261a6213250213092a7a297a6b5b9a5a3955293ba839253a681526153415041549032502130a9b8a3b85293ba5390439041325092a7a297a3955293914391ba93b892a7a297a1b5b9a5))).map Grid.toRows)
private def box26376_9_gram30_run32 : Option (Grid 12) := box26376_9_gram30_run32Rows.map Grid.ofRows
private theorem box26376_9_gram30_run32_eq : (box26376_9_gram30_run0.bind (run row26376Orientation.signs 32 0x312032b992a7a29721a6a6b5b9a5a9b3ba83ba539253a2615261a6213250213092a7a297a6b5b9a5a3955293ba839253a681526153415041549032502130a9b8a3b85293ba5390439041325092a7a297a3955293914391ba93b892a7a297a1b5b9a5)) = box26376_9_gram30_run32 := by decide +kernel

private def box26376_9_gram30_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_9_gram30_run32.bind (run row26376Orientation.signs 17 0x312032b992a7a29721a6a6b5b9a5a9b3ba83ba539253a2615261a6213250213092a7))).map Grid.toRows)
private def box26376_9_gram30_run64 : Option (Grid 12) := box26376_9_gram30_run64Rows.map Grid.ofRows
private theorem box26376_9_gram30_run64_eq : (box26376_9_gram30_run32.bind (run row26376Orientation.signs 17 0x312032b992a7a29721a6a6b5b9a5a9b3ba83ba539253a2615261a6213250213092a7)) = box26376_9_gram30_run64 := by decide +kernel

private theorem box26376_9_gram30_run : box26376_9_gram29_left.bind (run row26376Orientation.signs 81 0x312032b992a7a29721a6a6b5b9a5a9b3ba83ba539253a2615261a6213250213092a7a297a6b5b9a5a3955293ba839253a681526153415041549032502130a9b8a3b85293ba5390439041325092a7a297a3955293914391ba93b892a7a297a1b5b9a598a5a9b398b385b3ba838561526198412160325092a7a297a395a9b381b3ba83814350b16031a3b8a3959864a9b384b354b391b3ba83b953b04363b153b1b431) = box26376_9_gram30_run64 :=
  run_from_eq row26376Orientation.signs 32 49 0x312032b992a7a29721a6a6b5b9a5a9b3ba83ba539253a2615261a6213250213092a7a297a6b5b9a5a3955293ba839253a681526153415041549032502130a9b8a3b85293ba5390439041325092a7a297a3955293914391ba93b892a7a297a1b5b9a598a5a9b398b385b3ba838561526198412160325092a7a297a395a9b381b3ba83814350b16031a3b8a3959864a9b384b354b391b3ba83b953b04363b153b1b431 box26376_9_gram30_run0_eq (run_from_eq row26376Orientation.signs 32 17 0x312032b992a7a29721a6a6b5b9a5a9b3ba83ba539253a2615261a6213250213092a7a297a6b5b9a5a3955293ba839253a681526153415041549032502130a9b8a3b85293ba5390439041325092a7a297a3955293914391ba93b892a7a297a1b5b9a5 box26376_9_gram30_run32_eq (box26376_9_gram30_run64_eq))

def box26376_9_gram30 : Tree 12 := .close 81 0x312032b992a7a29721a6a6b5b9a5a9b3ba83ba539253a2615261a6213250213092a7a297a6b5b9a5a3955293ba839253a681526153415041549032502130a9b8a3b85293ba5390439041325092a7a297a3955293914391ba93b892a7a297a1b5b9a598a5a9b398b385b3ba838561526198412160325092a7a297a395a9b381b3ba83814350b16031a3b8a3959864a9b384b354b391b3ba83b953b04363b153b1b431
private theorem box26376_9_gram30_checked : box26376_9_gram30.checkToFrom row26376Orientation.signs (fun _ => false) box26376_9_gram29_left = true :=
  Tree.checkToFrom_close_eq box26376_9_gram30_run (by decide +kernel)

private def box26376_9_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_9_gram29_right.bind (run row26376Orientation.signs 4 0x81b3814384b3b431))).map Grid.toRows)
private def box26376_9_gram31_run0 : Option (Grid 12) := box26376_9_gram31_run0Rows.map Grid.ofRows
private theorem box26376_9_gram31_run0_eq : (box26376_9_gram29_right.bind (run row26376Orientation.signs 4 0x81b3814384b3b431)) = box26376_9_gram31_run0 := by decide +kernel

private theorem box26376_9_gram31_run : box26376_9_gram29_right.bind (run row26376Orientation.signs 4 0x81b3814384b3b431) = box26376_9_gram31_run0 :=
  box26376_9_gram31_run0_eq

private def box26376_9_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_9_gram31_run0 0 0 1 11 (120825180653453) false).map Grid.toRows)
private def box26376_9_gram31_left : Option (Grid 12) := box26376_9_gram31_leftRows.map Grid.ofRows
private theorem box26376_9_gram31_left_eq : splitChild? row26376Orientation.signs box26376_9_gram31_run0 0 0 1 11 (120825180653453) false = box26376_9_gram31_left := by decide +kernel

private def box26376_9_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_9_gram31_run0 0 0 1 11 (120825180653453) true).map Grid.toRows)
private def box26376_9_gram31_right : Option (Grid 12) := box26376_9_gram31_rightRows.map Grid.ofRows
private theorem box26376_9_gram31_right_eq : splitChild? row26376Orientation.signs box26376_9_gram31_run0 0 0 1 11 (120825180653453) true = box26376_9_gram31_right := by decide +kernel

private def box26376_9_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_9_gram31_left.bind (run row26376Orientation.signs 21 0x321032b921a892a7a297b9539253a281b2618261526121b03250a9b381b386b165b153b150b1ba81b031))).map Grid.toRows)
private def box26376_9_gram32_run0 : Option (Grid 12) := box26376_9_gram32_run0Rows.map Grid.ofRows
private theorem box26376_9_gram32_run0_eq : (box26376_9_gram31_left.bind (run row26376Orientation.signs 21 0x321032b921a892a7a297b9539253a281b2618261526121b03250a9b381b386b165b153b150b1ba81b031)) = box26376_9_gram32_run0 := by decide +kernel

private theorem box26376_9_gram32_run : box26376_9_gram31_left.bind (run row26376Orientation.signs 21 0x321032b921a892a7a297b9539253a281b2618261526121b03250a9b381b386b165b153b150b1ba81b031) = box26376_9_gram32_run0 :=
  box26376_9_gram32_run0_eq

def box26376_9_gram32 : Tree 12 := .close 21 0x321032b921a892a7a297b9539253a281b2618261526121b03250a9b381b386b165b153b150b1ba81b031
private theorem box26376_9_gram32_checked : box26376_9_gram32.checkToFrom row26376Orientation.signs (fun _ => false) box26376_9_gram31_left = true :=
  Tree.checkToFrom_close_eq box26376_9_gram32_run (by decide +kernel)

private def box26376_9_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_9_gram31_right.bind (run row26376Orientation.signs 27 0x321032a821a8a29782b6a1b5ba53925386b153b1b261526121b0325061b5a395b16593b4a9b381b3b95365b153b150b1ba81b431b031))).map Grid.toRows)
private def box26376_9_gram33_run0 : Option (Grid 12) := box26376_9_gram33_run0Rows.map Grid.ofRows
private theorem box26376_9_gram33_run0_eq : (box26376_9_gram31_right.bind (run row26376Orientation.signs 27 0x321032a821a8a29782b6a1b5ba53925386b153b1b261526121b0325061b5a395b16593b4a9b381b3b95365b153b150b1ba81b431b031)) = box26376_9_gram33_run0 := by decide +kernel

private theorem box26376_9_gram33_run : box26376_9_gram31_right.bind (run row26376Orientation.signs 27 0x321032a821a8a29782b6a1b5ba53925386b153b1b261526121b0325061b5a395b16593b4a9b381b3b95365b153b150b1ba81b431b031) = box26376_9_gram33_run0 :=
  box26376_9_gram33_run0_eq

def box26376_9_gram33 : Tree 12 := .close 27 0x321032a821a8a29782b6a1b5ba53925386b153b1b261526121b0325061b5a395b16593b4a9b381b3b95365b153b150b1ba81b431b031
private theorem box26376_9_gram33_checked : box26376_9_gram33.checkToFrom row26376Orientation.signs (fun _ => false) box26376_9_gram31_right = true :=
  Tree.checkToFrom_close_eq box26376_9_gram33_run (by decide +kernel)

def box26376_9_gram31 : Tree 12 := .split 4 0x81b3814384b3b431 1 11 (120825180653453) box26376_9_gram32 box26376_9_gram33
private theorem box26376_9_gram31_checked : box26376_9_gram31.checkToFrom row26376Orientation.signs (fun _ => false) box26376_9_gram29_right = true :=
  Tree.checkToFrom_split_eq box26376_9_gram31_run box26376_9_gram31_left_eq box26376_9_gram31_right_eq box26376_9_gram32_checked box26376_9_gram33_checked

def box26376_9_gram29 : Tree 12 := .split 6 0x32105261a395a9b3a3b853b1 3 11 (-53542011063871) box26376_9_gram30 box26376_9_gram31
private theorem box26376_9_gram29_checked : box26376_9_gram29.checkToFrom row26376Orientation.signs (fun _ => false) box26376_9_gram28_left = true :=
  Tree.checkToFrom_split_eq box26376_9_gram29_run box26376_9_gram29_left_eq box26376_9_gram29_right_eq box26376_9_gram30_checked box26376_9_gram31_checked

private theorem box26376_9_gram34_run : box26376_9_gram28_right.bind (run row26376Orientation.signs 0 0x0) = box26376_9_gram28_right :=
  run_from_zero row26376Orientation.signs 0 box26376_9_gram28_right

private def box26376_9_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_9_gram28_right 0 0 3 11 (-33392274929233) false).map Grid.toRows)
private def box26376_9_gram34_left : Option (Grid 12) := box26376_9_gram34_leftRows.map Grid.ofRows
private theorem box26376_9_gram34_left_eq : splitChild? row26376Orientation.signs box26376_9_gram28_right 0 0 3 11 (-33392274929233) false = box26376_9_gram34_left := by decide +kernel

private def box26376_9_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_9_gram28_right 0 0 3 11 (-33392274929233) true).map Grid.toRows)
private def box26376_9_gram34_right : Option (Grid 12) := box26376_9_gram34_rightRows.map Grid.ofRows
private theorem box26376_9_gram34_right_eq : splitChild? row26376Orientation.signs box26376_9_gram28_right 0 0 3 11 (-33392274929233) true = box26376_9_gram34_right := by decide +kernel

private def box26376_9_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_9_gram34_left.bind (run row26376Orientation.signs 6 0x321081b3814384b3b431b031))).map Grid.toRows)
private def box26376_9_gram35_run0 : Option (Grid 12) := box26376_9_gram35_run0Rows.map Grid.ofRows
private theorem box26376_9_gram35_run0_eq : (box26376_9_gram34_left.bind (run row26376Orientation.signs 6 0x321081b3814384b3b431b031)) = box26376_9_gram35_run0 := by decide +kernel

private theorem box26376_9_gram35_run : box26376_9_gram34_left.bind (run row26376Orientation.signs 6 0x321081b3814384b3b431b031) = box26376_9_gram35_run0 :=
  box26376_9_gram35_run0_eq

private def box26376_9_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_9_gram35_run0 0 0 1 11 (120760990992571) false).map Grid.toRows)
private def box26376_9_gram35_left : Option (Grid 12) := box26376_9_gram35_leftRows.map Grid.ofRows
private theorem box26376_9_gram35_left_eq : splitChild? row26376Orientation.signs box26376_9_gram35_run0 0 0 1 11 (120760990992571) false = box26376_9_gram35_left := by decide +kernel

private def box26376_9_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_9_gram35_run0 0 0 1 11 (120760990992571) true).map Grid.toRows)
private def box26376_9_gram35_right : Option (Grid 12) := box26376_9_gram35_rightRows.map Grid.ofRows
private theorem box26376_9_gram35_right_eq : splitChild? row26376Orientation.signs box26376_9_gram35_run0 0 0 1 11 (120760990992571) true = box26376_9_gram35_right := by decide +kernel

private def box26376_9_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_9_gram35_left.bind (run row26376Orientation.signs 24 0x21a8a297a9b3925381438261526121b03210a3b5326563b484b381b3b95386b165b153b1ba81b2615261b431b03121b0))).map Grid.toRows)
private def box26376_9_gram36_run0 : Option (Grid 12) := box26376_9_gram36_run0Rows.map Grid.ofRows
private theorem box26376_9_gram36_run0_eq : (box26376_9_gram35_left.bind (run row26376Orientation.signs 24 0x21a8a297a9b3925381438261526121b03210a3b5326563b484b381b3b95386b165b153b1ba81b2615261b431b03121b0)) = box26376_9_gram36_run0 := by decide +kernel

private theorem box26376_9_gram36_run : box26376_9_gram35_left.bind (run row26376Orientation.signs 24 0x21a8a297a9b3925381438261526121b03210a3b5326563b484b381b3b95386b165b153b1ba81b2615261b431b03121b0) = box26376_9_gram36_run0 :=
  box26376_9_gram36_run0_eq

def box26376_9_gram36 : Tree 12 := .close 24 0x21a8a297a9b3925381438261526121b03210a3b5326563b484b381b3b95386b165b153b1ba81b2615261b431b03121b0
private theorem box26376_9_gram36_checked : box26376_9_gram36.checkToFrom row26376Orientation.signs (fun _ => false) box26376_9_gram35_left = true :=
  Tree.checkToFrom_close_eq box26376_9_gram36_run (by decide +kernel)

private def box26376_9_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_9_gram35_right.bind (run row26376Orientation.signs 25 0x321032b921a892a7a29782b6a9b3b953925386b153b1ba81a281b2618261526121b0a3b8a1b561b5b16581b365b1ba81b031))).map Grid.toRows)
private def box26376_9_gram37_run0 : Option (Grid 12) := box26376_9_gram37_run0Rows.map Grid.ofRows
private theorem box26376_9_gram37_run0_eq : (box26376_9_gram35_right.bind (run row26376Orientation.signs 25 0x321032b921a892a7a29782b6a9b3b953925386b153b1ba81a281b2618261526121b0a3b8a1b561b5b16581b365b1ba81b031)) = box26376_9_gram37_run0 := by decide +kernel

private theorem box26376_9_gram37_run : box26376_9_gram35_right.bind (run row26376Orientation.signs 25 0x321032b921a892a7a29782b6a9b3b953925386b153b1ba81a281b2618261526121b0a3b8a1b561b5b16581b365b1ba81b031) = box26376_9_gram37_run0 :=
  box26376_9_gram37_run0_eq

def box26376_9_gram37 : Tree 12 := .close 25 0x321032b921a892a7a29782b6a9b3b953925386b153b1ba81a281b2618261526121b0a3b8a1b561b5b16581b365b1ba81b031
private theorem box26376_9_gram37_checked : box26376_9_gram37.checkToFrom row26376Orientation.signs (fun _ => false) box26376_9_gram35_right = true :=
  Tree.checkToFrom_close_eq box26376_9_gram37_run (by decide +kernel)

def box26376_9_gram35 : Tree 12 := .split 6 0x321081b3814384b3b431b031 1 11 (120760990992571) box26376_9_gram36 box26376_9_gram37
private theorem box26376_9_gram35_checked : box26376_9_gram35.checkToFrom row26376Orientation.signs (fun _ => false) box26376_9_gram34_left = true :=
  Tree.checkToFrom_split_eq box26376_9_gram35_run box26376_9_gram35_left_eq box26376_9_gram35_right_eq box26376_9_gram36_checked box26376_9_gram37_checked

private def box26376_9_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_9_gram34_right.bind (run row26376Orientation.signs 32 0x92a7a297a16592b386a1a681b261a2618261a62121803210a297a16592b386a1a681b2618261a6212180a297a16592b38143804386a1a681b2618261a621321092a7a297a16584b392b3a62121803210a297a16592b391b381438043a9b182a1b261a2618261b431a62121803210a297b16565b384b392b391b3b95381438043a9b186b163b153b1a681b2618261b43121803210b16565b384b38143804363b153b18261b43121b0b16565b384b382b391b386b163b153b1b261b431b03121803210b16565b38143804363b1826121b063b484b380b353b1b431b031))).map Grid.toRows)
private def box26376_9_gram38_run0 : Option (Grid 12) := box26376_9_gram38_run0Rows.map Grid.ofRows
private theorem box26376_9_gram38_run0_eq : (box26376_9_gram34_right.bind (run row26376Orientation.signs 32 0x92a7a297a16592b386a1a681b261a2618261a62121803210a297a16592b386a1a681b2618261a6212180a297a16592b38143804386a1a681b2618261a621321092a7a297a16584b392b3a62121803210a297a16592b391b381438043a9b182a1b261a2618261b431a62121803210a297b16565b384b392b391b3b95381438043a9b186b163b153b1a681b2618261b43121803210b16565b384b38143804363b153b18261b43121b0b16565b384b382b391b386b163b153b1b261b431b03121803210b16565b38143804363b1826121b063b484b380b353b1b431b031)) = box26376_9_gram38_run0 := by decide +kernel

private def box26376_9_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_9_gram38_run0.bind (run row26376Orientation.signs 32 0x92a7a297a16592b386a1a681b261a2618261a62121803210a297a16592b386a1a681b2618261a6212180a297a16592b38143804386a1a681b2618261a621321092a7a297a16584b392b3a62121803210a297a16592b391b381438043a9b182a1b261a2618261b431a62121803210a297b16565b384b392b391b3b95381438043a9b186b163b153b1a681b2618261b43121803210b16565b384b38143))).map Grid.toRows)
private def box26376_9_gram38_run32 : Option (Grid 12) := box26376_9_gram38_run32Rows.map Grid.ofRows
private theorem box26376_9_gram38_run32_eq : (box26376_9_gram38_run0.bind (run row26376Orientation.signs 32 0x92a7a297a16592b386a1a681b261a2618261a62121803210a297a16592b386a1a681b2618261a6212180a297a16592b38143804386a1a681b2618261a621321092a7a297a16584b392b3a62121803210a297a16592b391b381438043a9b182a1b261a2618261b431a62121803210a297b16565b384b392b391b3b95381438043a9b186b163b153b1a681b2618261b43121803210b16565b384b38143)) = box26376_9_gram38_run32 := by decide +kernel

private def box26376_9_gram38_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_9_gram38_run32.bind (run row26376Orientation.signs 32 0x92a7a297a16592b386a1a681b261a2618261a62121803210a297a16592b386a1a681b2618261a6212180a297a16592b38143804386a1a681b2618261a621321092a7a297a16584b392b3a62121803210a297a16592b391b381438043))).map Grid.toRows)
private def box26376_9_gram38_run64 : Option (Grid 12) := box26376_9_gram38_run64Rows.map Grid.ofRows
private theorem box26376_9_gram38_run64_eq : (box26376_9_gram38_run32.bind (run row26376Orientation.signs 32 0x92a7a297a16592b386a1a681b261a2618261a62121803210a297a16592b386a1a681b2618261a6212180a297a16592b38143804386a1a681b2618261a621321092a7a297a16584b392b3a62121803210a297a16592b391b381438043)) = box26376_9_gram38_run64 := by decide +kernel

private def box26376_9_gram38_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_9_gram38_run64.bind (run row26376Orientation.signs 14 0x92a7a297a16592b386a1a681b261a2618261a62121803210a297a165))).map Grid.toRows)
private def box26376_9_gram38_run96 : Option (Grid 12) := box26376_9_gram38_run96Rows.map Grid.ofRows
private theorem box26376_9_gram38_run96_eq : (box26376_9_gram38_run64.bind (run row26376Orientation.signs 14 0x92a7a297a16592b386a1a681b261a2618261a62121803210a297a165)) = box26376_9_gram38_run96 := by decide +kernel

private theorem box26376_9_gram38_run : box26376_9_gram34_right.bind (run row26376Orientation.signs 110 0x92a7a297a16592b386a1a681b261a2618261a62121803210a297a16592b386a1a681b2618261a6212180a297a16592b38143804386a1a681b2618261a621321092a7a297a16584b392b3a62121803210a297a16592b391b381438043a9b182a1b261a2618261b431a62121803210a297b16565b384b392b391b3b95381438043a9b186b163b153b1a681b2618261b43121803210b16565b384b38143804363b153b18261b43121b0b16565b384b382b391b386b163b153b1b261b431b03121803210b16565b38143804363b1826121b063b484b380b353b1b431b031) = box26376_9_gram38_run96 :=
  run_from_eq row26376Orientation.signs 32 78 0x92a7a297a16592b386a1a681b261a2618261a62121803210a297a16592b386a1a681b2618261a6212180a297a16592b38143804386a1a681b2618261a621321092a7a297a16584b392b3a62121803210a297a16592b391b381438043a9b182a1b261a2618261b431a62121803210a297b16565b384b392b391b3b95381438043a9b186b163b153b1a681b2618261b43121803210b16565b384b38143804363b153b18261b43121b0b16565b384b382b391b386b163b153b1b261b431b03121803210b16565b38143804363b1826121b063b484b380b353b1b431b031 box26376_9_gram38_run0_eq (run_from_eq row26376Orientation.signs 32 46 0x92a7a297a16592b386a1a681b261a2618261a62121803210a297a16592b386a1a681b2618261a6212180a297a16592b38143804386a1a681b2618261a621321092a7a297a16584b392b3a62121803210a297a16592b391b381438043a9b182a1b261a2618261b431a62121803210a297b16565b384b392b391b3b95381438043a9b186b163b153b1a681b2618261b43121803210b16565b384b38143 box26376_9_gram38_run32_eq (run_from_eq row26376Orientation.signs 32 14 0x92a7a297a16592b386a1a681b261a2618261a62121803210a297a16592b386a1a681b2618261a6212180a297a16592b38143804386a1a681b2618261a621321092a7a297a16584b392b3a62121803210a297a16592b391b381438043 box26376_9_gram38_run64_eq (box26376_9_gram38_run96_eq)))

private def box26376_9_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_9_gram38_run96 0 0 1 11 (120387949336412) false).map Grid.toRows)
private def box26376_9_gram38_left : Option (Grid 12) := box26376_9_gram38_leftRows.map Grid.ofRows
private theorem box26376_9_gram38_left_eq : splitChild? row26376Orientation.signs box26376_9_gram38_run96 0 0 1 11 (120387949336412) false = box26376_9_gram38_left := by decide +kernel

private def box26376_9_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_9_gram38_run96 0 0 1 11 (120387949336412) true).map Grid.toRows)
private def box26376_9_gram38_right : Option (Grid 12) := box26376_9_gram38_rightRows.map Grid.ofRows
private theorem box26376_9_gram38_right_eq : splitChild? row26376Orientation.signs box26376_9_gram38_run96 0 0 1 11 (120387949336412) true = box26376_9_gram38_right := by decide +kernel

private def box26376_9_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_9_gram38_left.bind (run row26376Orientation.signs 16 0x321032b921a892a7a29782b6a16565b392b3b953a9b163b153b1b261a26121b0))).map Grid.toRows)
private def box26376_9_gram39_run0 : Option (Grid 12) := box26376_9_gram39_run0Rows.map Grid.ofRows
private theorem box26376_9_gram39_run0_eq : (box26376_9_gram38_left.bind (run row26376Orientation.signs 16 0x321032b921a892a7a29782b6a16565b392b3b953a9b163b153b1b261a26121b0)) = box26376_9_gram39_run0 := by decide +kernel

private theorem box26376_9_gram39_run : box26376_9_gram38_left.bind (run row26376Orientation.signs 16 0x321032b921a892a7a29782b6a16565b392b3b953a9b163b153b1b261a26121b0) = box26376_9_gram39_run0 :=
  box26376_9_gram39_run0_eq

def box26376_9_gram39 : Tree 12 := .close 16 0x321032b921a892a7a29782b6a16565b392b3b953a9b163b153b1b261a26121b0
private theorem box26376_9_gram39_checked : box26376_9_gram39.checkToFrom row26376Orientation.signs (fun _ => false) box26376_9_gram38_left = true :=
  Tree.checkToFrom_close_eq box26376_9_gram39_run (by decide +kernel)

private def box26376_9_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_9_gram38_right.bind (run row26376Orientation.signs 32 0xa094a964a4839653905390a2a492a972a062906263b153b160b150b1a681a081a461a361a2614261a0616341b0316031a621602121b092a7a29742b661b5b165a16563b465b384b392b380b3b953a9b163b153b1a681b261a261b431b031a62121803210))).map Grid.toRows)
private def box26376_9_gram40_run0 : Option (Grid 12) := box26376_9_gram40_run0Rows.map Grid.ofRows
private theorem box26376_9_gram40_run0_eq : (box26376_9_gram38_right.bind (run row26376Orientation.signs 32 0xa094a964a4839653905390a2a492a972a062906263b153b160b150b1a681a081a461a361a2614261a0616341b0316031a621602121b092a7a29742b661b5b165a16563b465b384b392b380b3b953a9b163b153b1a681b261a261b431b031a62121803210)) = box26376_9_gram40_run0 := by decide +kernel

private def box26376_9_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_9_gram40_run0.bind (run row26376Orientation.signs 18 0xa094a964a4839653905390a2a492a972a062906263b153b160b150b1a681a081a461a361))).map Grid.toRows)
private def box26376_9_gram40_run32 : Option (Grid 12) := box26376_9_gram40_run32Rows.map Grid.ofRows
private theorem box26376_9_gram40_run32_eq : (box26376_9_gram40_run0.bind (run row26376Orientation.signs 18 0xa094a964a4839653905390a2a492a972a062906263b153b160b150b1a681a081a461a361)) = box26376_9_gram40_run32 := by decide +kernel

private theorem box26376_9_gram40_run : box26376_9_gram38_right.bind (run row26376Orientation.signs 50 0xa094a964a4839653905390a2a492a972a062906263b153b160b150b1a681a081a461a361a2614261a0616341b0316031a621602121b092a7a29742b661b5b165a16563b465b384b392b380b3b953a9b163b153b1a681b261a261b431b031a62121803210) = box26376_9_gram40_run32 :=
  run_from_eq row26376Orientation.signs 32 18 0xa094a964a4839653905390a2a492a972a062906263b153b160b150b1a681a081a461a361a2614261a0616341b0316031a621602121b092a7a29742b661b5b165a16563b465b384b392b380b3b953a9b163b153b1a681b261a261b431b031a62121803210 box26376_9_gram40_run0_eq (box26376_9_gram40_run32_eq)

def box26376_9_gram40 : Tree 12 := .close 50 0xa094a964a4839653905390a2a492a972a062906263b153b160b150b1a681a081a461a361a2614261a0616341b0316031a621602121b092a7a29742b661b5b165a16563b465b384b392b380b3b953a9b163b153b1a681b261a261b431b031a62121803210
private theorem box26376_9_gram40_checked : box26376_9_gram40.checkToFrom row26376Orientation.signs (fun _ => false) box26376_9_gram38_right = true :=
  Tree.checkToFrom_close_eq box26376_9_gram40_run (by decide +kernel)

def box26376_9_gram38 : Tree 12 := .split 110 0x92a7a297a16592b386a1a681b261a2618261a62121803210a297a16592b386a1a681b2618261a6212180a297a16592b38143804386a1a681b2618261a621321092a7a297a16584b392b3a62121803210a297a16592b391b381438043a9b182a1b261a2618261b431a62121803210a297b16565b384b392b391b3b95381438043a9b186b163b153b1a681b2618261b43121803210b16565b384b38143804363b153b18261b43121b0b16565b384b382b391b386b163b153b1b261b431b03121803210b16565b38143804363b1826121b063b484b380b353b1b431b031 1 11 (120387949336412) box26376_9_gram39 box26376_9_gram40
private theorem box26376_9_gram38_checked : box26376_9_gram38.checkToFrom row26376Orientation.signs (fun _ => false) box26376_9_gram34_right = true :=
  Tree.checkToFrom_split_eq box26376_9_gram38_run box26376_9_gram38_left_eq box26376_9_gram38_right_eq box26376_9_gram39_checked box26376_9_gram40_checked

def box26376_9_gram34 : Tree 12 := .split 0 0x0 3 11 (-33392274929233) box26376_9_gram35 box26376_9_gram38
private theorem box26376_9_gram34_checked : box26376_9_gram34.checkToFrom row26376Orientation.signs (fun _ => false) box26376_9_gram28_right = true :=
  Tree.checkToFrom_split_eq box26376_9_gram34_run box26376_9_gram34_left_eq box26376_9_gram34_right_eq box26376_9_gram35_checked box26376_9_gram38_checked

def box26376_9_gram28 : Tree 12 := .split 18 0x65b1b16565b1b16565b1a6b882b661b5a0b5b16591b4b04386b165b150b1ba81b431b031 3 11 (-43467142996552) box26376_9_gram29 box26376_9_gram34
private theorem box26376_9_gram28_checked : box26376_9_gram28.checkToFrom row26376Orientation.signs (fun _ => false) box26376_9_gram16_right = true :=
  Tree.checkToFrom_split_eq box26376_9_gram28_run box26376_9_gram28_left_eq box26376_9_gram28_right_eq box26376_9_gram29_checked box26376_9_gram34_checked

def box26376_9_gram16 : Tree 12 := .split 0 0x0 1 11 (112109633689936) box26376_9_gram17 box26376_9_gram28
theorem box26376_9_gram16_checked : box26376_9_gram16.checkToFrom row26376Orientation.signs (fun _ => false) box26376_9_gram10_right = true :=
  Tree.checkToFrom_split_eq box26376_9_gram16_run box26376_9_gram16_left_eq box26376_9_gram16_right_eq box26376_9_gram17_checked box26376_9_gram28_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
