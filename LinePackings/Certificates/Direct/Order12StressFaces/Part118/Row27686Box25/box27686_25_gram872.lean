module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box25.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box25.Bounds

/-! # Gram checks for row 27686 on coherence interval 25

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_25_gram872_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram826_right.bind (run row27686Orientation.signs 30 0x2130321021737632732163212130321021732130321021736152213032105273217376535371954192302130632032102173607275a1547170312130))).map Grid.toRows)
private def box27686_25_gram872_run0 : Option (Grid 12) := box27686_25_gram872_run0Rows.map Grid.ofRows
private theorem box27686_25_gram872_run0_eq : (box27686_25_gram826_right.bind (run row27686Orientation.signs 30 0x2130321021737632732163212130321021732130321021736152213032105273217376535371954192302130632032102173607275a1547170312130)) = box27686_25_gram872_run0 := by decide +kernel

private theorem box27686_25_gram872_run : box27686_25_gram826_right.bind (run row27686Orientation.signs 30 0x2130321021737632732163212130321021732130321021736152213032105273217376535371954192302130632032102173607275a1547170312130) = box27686_25_gram872_run0 :=
  box27686_25_gram872_run0_eq

private def box27686_25_gram872_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram872_run0 0 0 1 10 (132396995613964) false).map Grid.toRows)
private def box27686_25_gram872_left : Option (Grid 12) := box27686_25_gram872_leftRows.map Grid.ofRows
private theorem box27686_25_gram872_left_eq : splitChild? row27686Orientation.signs box27686_25_gram872_run0 0 0 1 10 (132396995613964) false = box27686_25_gram872_left := by decide +kernel

private def box27686_25_gram872_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram872_run0 0 0 1 10 (132396995613964) true).map Grid.toRows)
private def box27686_25_gram872_right : Option (Grid 12) := box27686_25_gram872_rightRows.map Grid.ofRows
private theorem box27686_25_gram872_right_eq : splitChild? row27686Orientation.signs box27686_25_gram872_run0 0 0 1 10 (132396995613964) true = box27686_25_gram872_right := by decide +kernel

private def box27686_25_gram873_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram872_left.bind (run row27686Orientation.signs 21 0x547175a3713275a1a37153714031762173212130321043a761752173713287a175a1a471a37176217321))).map Grid.toRows)
private def box27686_25_gram873_run0 : Option (Grid 12) := box27686_25_gram873_run0Rows.map Grid.ofRows
private theorem box27686_25_gram873_run0_eq : (box27686_25_gram872_left.bind (run row27686Orientation.signs 21 0x547175a3713275a1a37153714031762173212130321043a761752173713287a175a1a471a37176217321)) = box27686_25_gram873_run0 := by decide +kernel

private theorem box27686_25_gram873_run : box27686_25_gram872_left.bind (run row27686Orientation.signs 21 0x547175a3713275a1a37153714031762173212130321043a761752173713287a175a1a471a37176217321) = box27686_25_gram873_run0 :=
  box27686_25_gram873_run0_eq

private def box27686_25_gram873_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram873_run0 0 0 3 7 (9061547048744) false).map Grid.toRows)
private def box27686_25_gram873_left : Option (Grid 12) := box27686_25_gram873_leftRows.map Grid.ofRows
private theorem box27686_25_gram873_left_eq : splitChild? row27686Orientation.signs box27686_25_gram873_run0 0 0 3 7 (9061547048744) false = box27686_25_gram873_left := by decide +kernel

private def box27686_25_gram873_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram873_run0 0 0 3 7 (9061547048744) true).map Grid.toRows)
private def box27686_25_gram873_right : Option (Grid 12) := box27686_25_gram873_rightRows.map Grid.ofRows
private theorem box27686_25_gram873_right_eq : splitChild? row27686Orientation.signs box27686_25_gram873_run0 0 0 3 7 (9061547048744) true = box27686_25_gram873_right := by decide +kernel

private def box27686_25_gram874_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram873_left.bind (run row27686Orientation.signs 32 0x96b898b68673985396439543637264715471537143717621732163212130321086b998b661a5617587a375a36493867385732173985396439543647263729642763264327132857164715471a3715371437142714231a6217621732163219540923021303210617587a375a32173507371327032a37153717031))).map Grid.toRows)
private def box27686_25_gram874_run0 : Option (Grid 12) := box27686_25_gram874_run0Rows.map Grid.ofRows
private theorem box27686_25_gram874_run0_eq : (box27686_25_gram873_left.bind (run row27686Orientation.signs 32 0x96b898b68673985396439543637264715471537143717621732163212130321086b998b661a5617587a375a36493867385732173985396439543647263729642763264327132857164715471a3715371437142714231a6217621732163219540923021303210617587a375a32173507371327032a37153717031)) = box27686_25_gram874_run0 := by decide +kernel

private def box27686_25_gram874_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram874_run0.bind (run row27686Orientation.signs 29 0x96b898b68673985396439543637264715471537143717621732163212130321086b998b661a5617587a375a36493867385732173985396439543))).map Grid.toRows)
private def box27686_25_gram874_run32 : Option (Grid 12) := box27686_25_gram874_run32Rows.map Grid.ofRows
private theorem box27686_25_gram874_run32_eq : (box27686_25_gram874_run0.bind (run row27686Orientation.signs 29 0x96b898b68673985396439543637264715471537143717621732163212130321086b998b661a5617587a375a36493867385732173985396439543)) = box27686_25_gram874_run32 := by decide +kernel

private theorem box27686_25_gram874_run : box27686_25_gram873_left.bind (run row27686Orientation.signs 61 0x96b898b68673985396439543637264715471537143717621732163212130321086b998b661a5617587a375a36493867385732173985396439543647263729642763264327132857164715471a3715371437142714231a6217621732163219540923021303210617587a375a32173507371327032a37153717031) = box27686_25_gram874_run32 :=
  run_from_eq row27686Orientation.signs 32 29 0x96b898b68673985396439543637264715471537143717621732163212130321086b998b661a5617587a375a36493867385732173985396439543647263729642763264327132857164715471a3715371437142714231a6217621732163219540923021303210617587a375a32173507371327032a37153717031 box27686_25_gram874_run0_eq (box27686_25_gram874_run32_eq)

def box27686_25_gram874 : Tree 12 := .close 61 0x96b898b68673985396439543637264715471537143717621732163212130321086b998b661a5617587a375a36493867385732173985396439543647263729642763264327132857164715471a3715371437142714231a6217621732163219540923021303210617587a375a32173507371327032a37153717031
private theorem box27686_25_gram874_checked : box27686_25_gram874.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram873_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram874_run (by decide +kernel)

private def box27686_25_gram875_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram873_right.bind (run row27686Orientation.signs 23 0x43714031a273217364727632713270329731423163212130321061a521734371a6212130321043a7a2732173a073))).map Grid.toRows)
private def box27686_25_gram875_run0 : Option (Grid 12) := box27686_25_gram875_run0Rows.map Grid.ofRows
private theorem box27686_25_gram875_run0_eq : (box27686_25_gram873_right.bind (run row27686Orientation.signs 23 0x43714031a273217364727632713270329731423163212130321061a521734371a6212130321043a7a2732173a073)) = box27686_25_gram875_run0 := by decide +kernel

private theorem box27686_25_gram875_run : box27686_25_gram873_right.bind (run row27686Orientation.signs 23 0x43714031a273217364727632713270329731423163212130321061a521734371a6212130321043a7a2732173a073) = box27686_25_gram875_run0 :=
  box27686_25_gram875_run0_eq

private def box27686_25_gram875_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram875_run0 0 0 1 10 (125129881376911) false).map Grid.toRows)
private def box27686_25_gram875_left : Option (Grid 12) := box27686_25_gram875_leftRows.map Grid.ofRows
private theorem box27686_25_gram875_left_eq : splitChild? row27686Orientation.signs box27686_25_gram875_run0 0 0 1 10 (125129881376911) false = box27686_25_gram875_left := by decide +kernel

private def box27686_25_gram875_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram875_run0 0 0 1 10 (125129881376911) true).map Grid.toRows)
private def box27686_25_gram875_right : Option (Grid 12) := box27686_25_gram875_rightRows.map Grid.ofRows
private theorem box27686_25_gram875_right_eq : splitChild? row27686Orientation.signs box27686_25_gram875_run0 0 0 1 10 (125129881376911) true = box27686_25_gram875_right := by decide +kernel

private def box27686_25_gram876_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram875_left.bind (run row27686Orientation.signs 14 0x914061a58273a62161a5a62161a587a375a3a621a32161a575a1a621))).map Grid.toRows)
private def box27686_25_gram876_run0 : Option (Grid 12) := box27686_25_gram876_run0Rows.map Grid.ofRows
private theorem box27686_25_gram876_run0_eq : (box27686_25_gram875_left.bind (run row27686Orientation.signs 14 0x914061a58273a62161a5a62161a587a375a3a621a32161a575a1a621)) = box27686_25_gram876_run0 := by decide +kernel

private theorem box27686_25_gram876_run : box27686_25_gram875_left.bind (run row27686Orientation.signs 14 0x914061a58273a62161a5a62161a587a375a3a621a32161a575a1a621) = box27686_25_gram876_run0 :=
  box27686_25_gram876_run0_eq

private def box27686_25_gram876_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram876_run0 0 0 1 7 (-42706376222474) false).map Grid.toRows)
private def box27686_25_gram876_left : Option (Grid 12) := box27686_25_gram876_leftRows.map Grid.ofRows
private theorem box27686_25_gram876_left_eq : splitChild? row27686Orientation.signs box27686_25_gram876_run0 0 0 1 7 (-42706376222474) false = box27686_25_gram876_left := by decide +kernel

private def box27686_25_gram876_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram876_run0 0 0 1 7 (-42706376222474) true).map Grid.toRows)
private def box27686_25_gram876_right : Option (Grid 12) := box27686_25_gram876_rightRows.map Grid.ofRows
private theorem box27686_25_gram876_right_eq : splitChild? row27686Orientation.signs box27686_25_gram876_run0 0 0 1 7 (-42706376222474) true = box27686_25_gram876_right := by decide +kernel

private def box27686_25_gram877_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram876_left.bind (run row27686Orientation.signs 17 0x96b898b686219840961084a787a382a380a3a273807391436072a471a37143716021))).map Grid.toRows)
private def box27686_25_gram877_run0 : Option (Grid 12) := box27686_25_gram877_run0Rows.map Grid.ofRows
private theorem box27686_25_gram877_run0_eq : (box27686_25_gram876_left.bind (run row27686Orientation.signs 17 0x96b898b686219840961084a787a382a380a3a273807391436072a471a37143716021)) = box27686_25_gram877_run0 := by decide +kernel

private theorem box27686_25_gram877_run : box27686_25_gram876_left.bind (run row27686Orientation.signs 17 0x96b898b686219840961084a787a382a380a3a273807391436072a471a37143716021) = box27686_25_gram877_run0 :=
  box27686_25_gram877_run0_eq

def box27686_25_gram877 : Tree 12 := .close 17 0x96b898b686219840961084a787a382a380a3a273807391436072a471a37143716021
private theorem box27686_25_gram877_checked : box27686_25_gram877.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram876_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram877_run (by decide +kernel)

private def box27686_25_gram878_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram876_right.bind (run row27686Orientation.signs 32 0xb064b4936493b08380736471b3714371703140317621732163216021213096103210b17661a564756175b79487a375a3b193b783217391436072b1627632713287a175a154a1a471a3716371537143719731a62176217321))).map Grid.toRows)
private def box27686_25_gram878_run0 : Option (Grid 12) := box27686_25_gram878_run0Rows.map Grid.ofRows
private theorem box27686_25_gram878_run0_eq : (box27686_25_gram876_right.bind (run row27686Orientation.signs 32 0xb064b4936493b08380736471b3714371703140317621732163216021213096103210b17661a564756175b79487a375a3b193b783217391436072b1627632713287a175a154a1a471a3716371537143719731a62176217321)) = box27686_25_gram878_run0 := by decide +kernel

private def box27686_25_gram878_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram878_run0.bind (run row27686Orientation.signs 12 0xb064b4936493b08380736471b37143717031403176217321))).map Grid.toRows)
private def box27686_25_gram878_run32 : Option (Grid 12) := box27686_25_gram878_run32Rows.map Grid.ofRows
private theorem box27686_25_gram878_run32_eq : (box27686_25_gram878_run0.bind (run row27686Orientation.signs 12 0xb064b4936493b08380736471b37143717031403176217321)) = box27686_25_gram878_run32 := by decide +kernel

private theorem box27686_25_gram878_run : box27686_25_gram876_right.bind (run row27686Orientation.signs 44 0xb064b4936493b08380736471b3714371703140317621732163216021213096103210b17661a564756175b79487a375a3b193b783217391436072b1627632713287a175a154a1a471a3716371537143719731a62176217321) = box27686_25_gram878_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0xb064b4936493b08380736471b3714371703140317621732163216021213096103210b17661a564756175b79487a375a3b193b783217391436072b1627632713287a175a154a1a471a3716371537143719731a62176217321 box27686_25_gram878_run0_eq (box27686_25_gram878_run32_eq)

def box27686_25_gram878 : Tree 12 := .close 44 0xb064b4936493b08380736471b3714371703140317621732163216021213096103210b17661a564756175b79487a375a3b193b783217391436072b1627632713287a175a154a1a471a3716371537143719731a62176217321
private theorem box27686_25_gram878_checked : box27686_25_gram878.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram876_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram878_run (by decide +kernel)

def box27686_25_gram876 : Tree 12 := .split 14 0x914061a58273a62161a5a62161a587a375a3a621a32161a575a1a621 1 7 (-42706376222474) box27686_25_gram877 box27686_25_gram878
private theorem box27686_25_gram876_checked : box27686_25_gram876.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram875_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram876_run box27686_25_gram876_left_eq box27686_25_gram876_right_eq box27686_25_gram877_checked box27686_25_gram878_checked

private def box27686_25_gram879_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram875_right.bind (run row27686Orientation.signs 32 0x21b6b264b493b193b283b371b176b781b17661a5b794b16276329731a62176216321b29661a5a6219640914061a5647575a390a360727632a62176216321602192a06490a940964061a5647590a36072a62176216021a94061a590a3b19382739143647153714031a621a021a94043a761a5a97487a375a3b783a27387a175a154a1a471a371a621a021))).map Grid.toRows)
private def box27686_25_gram879_run0 : Option (Grid 12) := box27686_25_gram879_run0Rows.map Grid.ofRows
private theorem box27686_25_gram879_run0_eq : (box27686_25_gram875_right.bind (run row27686Orientation.signs 32 0x21b6b264b493b193b283b371b176b781b17661a5b794b16276329731a62176216321b29661a5a6219640914061a5647575a390a360727632a62176216321602192a06490a940964061a5647590a36072a62176216021a94061a590a3b19382739143647153714031a621a021a94043a761a5a97487a375a3b783a27387a175a154a1a471a371a621a021)) = box27686_25_gram879_run0 := by decide +kernel

private def box27686_25_gram879_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram879_run0.bind (run row27686Orientation.signs 32 0x21b6b264b493b193b283b371b176b781b17661a5b794b16276329731a62176216321b29661a5a6219640914061a5647575a390a360727632a62176216321602192a06490a940964061a5))).map Grid.toRows)
private def box27686_25_gram879_run32 : Option (Grid 12) := box27686_25_gram879_run32Rows.map Grid.ofRows
private theorem box27686_25_gram879_run32_eq : (box27686_25_gram879_run0.bind (run row27686Orientation.signs 32 0x21b6b264b493b193b283b371b176b781b17661a5b794b16276329731a62176216321b29661a5a6219640914061a5647575a390a360727632a62176216321602192a06490a940964061a5)) = box27686_25_gram879_run32 := by decide +kernel

private def box27686_25_gram879_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram879_run32.bind (run row27686Orientation.signs 5 0x21b6b264b493b193b283))).map Grid.toRows)
private def box27686_25_gram879_run64 : Option (Grid 12) := box27686_25_gram879_run64Rows.map Grid.ofRows
private theorem box27686_25_gram879_run64_eq : (box27686_25_gram879_run32.bind (run row27686Orientation.signs 5 0x21b6b264b493b193b283)) = box27686_25_gram879_run64 := by decide +kernel

private theorem box27686_25_gram879_run : box27686_25_gram875_right.bind (run row27686Orientation.signs 69 0x21b6b264b493b193b283b371b176b781b17661a5b794b16276329731a62176216321b29661a5a6219640914061a5647575a390a360727632a62176216321602192a06490a940964061a5647590a36072a62176216021a94061a590a3b19382739143647153714031a621a021a94043a761a5a97487a375a3b783a27387a175a154a1a471a371a621a021) = box27686_25_gram879_run64 :=
  run_from_eq row27686Orientation.signs 32 37 0x21b6b264b493b193b283b371b176b781b17661a5b794b16276329731a62176216321b29661a5a6219640914061a5647575a390a360727632a62176216321602192a06490a940964061a5647590a36072a62176216021a94061a590a3b19382739143647153714031a621a021a94043a761a5a97487a375a3b783a27387a175a154a1a471a371a621a021 box27686_25_gram879_run0_eq (run_from_eq row27686Orientation.signs 32 5 0x21b6b264b493b193b283b371b176b781b17661a5b794b16276329731a62176216321b29661a5a6219640914061a5647575a390a360727632a62176216321602192a06490a940964061a5 box27686_25_gram879_run32_eq (box27686_25_gram879_run64_eq))

def box27686_25_gram879 : Tree 12 := .close 69 0x21b6b264b493b193b283b371b176b781b17661a5b794b16276329731a62176216321b29661a5a6219640914061a5647575a390a360727632a62176216321602192a06490a940964061a5647590a36072a62176216021a94061a590a3b19382739143647153714031a621a021a94043a761a5a97487a375a3b783a27387a175a154a1a471a371a621a021
private theorem box27686_25_gram879_checked : box27686_25_gram879.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram875_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram879_run (by decide +kernel)

def box27686_25_gram875 : Tree 12 := .split 23 0x43714031a273217364727632713270329731423163212130321061a521734371a6212130321043a7a2732173a073 1 10 (125129881376911) box27686_25_gram876 box27686_25_gram879
private theorem box27686_25_gram875_checked : box27686_25_gram875.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram873_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram875_run box27686_25_gram875_left_eq box27686_25_gram875_right_eq box27686_25_gram876_checked box27686_25_gram879_checked

def box27686_25_gram873 : Tree 12 := .split 21 0x547175a3713275a1a37153714031762173212130321043a761752173713287a175a1a471a37176217321 3 7 (9061547048744) box27686_25_gram874 box27686_25_gram875
private theorem box27686_25_gram873_checked : box27686_25_gram873.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram872_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram873_run box27686_25_gram873_left_eq box27686_25_gram873_right_eq box27686_25_gram874_checked box27686_25_gram875_checked

private def box27686_25_gram880_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram872_right.bind (run row27686Orientation.signs 32 0xa940617575a390a353714031a94075a353714371a0314031a021321043a775a3a27321737132a471a37153714371762173212130321043a76175a97475a32173a073713287a1a45197317621a321732121303210))).map Grid.toRows)
private def box27686_25_gram880_run0 : Option (Grid 12) := box27686_25_gram880_run0Rows.map Grid.ofRows
private theorem box27686_25_gram880_run0_eq : (box27686_25_gram872_right.bind (run row27686Orientation.signs 32 0xa940617575a390a353714031a94075a353714371a0314031a021321043a775a3a27321737132a471a37153714371762173212130321043a76175a97475a32173a073713287a1a45197317621a321732121303210)) = box27686_25_gram880_run0 := by decide +kernel

private def box27686_25_gram880_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram880_run0.bind (run row27686Orientation.signs 10 0xa940617575a390a353714031a94075a353714371))).map Grid.toRows)
private def box27686_25_gram880_run32 : Option (Grid 12) := box27686_25_gram880_run32Rows.map Grid.ofRows
private theorem box27686_25_gram880_run32_eq : (box27686_25_gram880_run0.bind (run row27686Orientation.signs 10 0xa940617575a390a353714031a94075a353714371)) = box27686_25_gram880_run32 := by decide +kernel

private theorem box27686_25_gram880_run : box27686_25_gram872_right.bind (run row27686Orientation.signs 42 0xa940617575a390a353714031a94075a353714371a0314031a021321043a775a3a27321737132a471a37153714371762173212130321043a76175a97475a32173a073713287a1a45197317621a321732121303210) = box27686_25_gram880_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0xa940617575a390a353714031a94075a353714371a0314031a021321043a775a3a27321737132a471a37153714371762173212130321043a76175a97475a32173a073713287a1a45197317621a321732121303210 box27686_25_gram880_run0_eq (box27686_25_gram880_run32_eq)

private def box27686_25_gram880_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram880_run32 0 0 3 7 (9061547048744) false).map Grid.toRows)
private def box27686_25_gram880_left : Option (Grid 12) := box27686_25_gram880_leftRows.map Grid.ofRows
private theorem box27686_25_gram880_left_eq : splitChild? row27686Orientation.signs box27686_25_gram880_run32 0 0 3 7 (9061547048744) false = box27686_25_gram880_left := by decide +kernel

private def box27686_25_gram880_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram880_run32 0 0 3 7 (9061547048744) true).map Grid.toRows)
private def box27686_25_gram880_right : Option (Grid 12) := box27686_25_gram880_rightRows.map Grid.ofRows
private theorem box27686_25_gram880_right_eq : splitChild? row27686Orientation.signs box27686_25_gram880_run32 0 0 3 7 (9061547048744) true = box27686_25_gram880_right := by decide +kernel

private def box27686_25_gram881_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram880_left.bind (run row27686Orientation.signs 32 0x63b996b898b6b376b3756375b79475a3b78386739853954363729562853282a15471a3715371437182719731762173216321914021309610321082a761a5617587a375a392a352a390a3a2735273a1732173a073a653914363726072763271327032a3716371537143717031))).map Grid.toRows)
private def box27686_25_gram881_run0 : Option (Grid 12) := box27686_25_gram881_run0Rows.map Grid.ofRows
private theorem box27686_25_gram881_run0_eq : (box27686_25_gram880_left.bind (run row27686Orientation.signs 32 0x63b996b898b6b376b3756375b79475a3b78386739853954363729562853282a15471a3715371437182719731762173216321914021309610321082a761a5617587a375a392a352a390a3a2735273a1732173a073a653914363726072763271327032a3716371537143717031)) = box27686_25_gram881_run0 := by decide +kernel

private def box27686_25_gram881_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram881_run0.bind (run row27686Orientation.signs 22 0x63b996b898b6b376b3756375b79475a3b78386739853954363729562853282a15471a3715371437182719731))).map Grid.toRows)
private def box27686_25_gram881_run32 : Option (Grid 12) := box27686_25_gram881_run32Rows.map Grid.ofRows
private theorem box27686_25_gram881_run32_eq : (box27686_25_gram881_run0.bind (run row27686Orientation.signs 22 0x63b996b898b6b376b3756375b79475a3b78386739853954363729562853282a15471a3715371437182719731)) = box27686_25_gram881_run32 := by decide +kernel

private theorem box27686_25_gram881_run : box27686_25_gram880_left.bind (run row27686Orientation.signs 54 0x63b996b898b6b376b3756375b79475a3b78386739853954363729562853282a15471a3715371437182719731762173216321914021309610321082a761a5617587a375a392a352a390a3a2735273a1732173a073a653914363726072763271327032a3716371537143717031) = box27686_25_gram881_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x63b996b898b6b376b3756375b79475a3b78386739853954363729562853282a15471a3715371437182719731762173216321914021309610321082a761a5617587a375a392a352a390a3a2735273a1732173a073a653914363726072763271327032a3716371537143717031 box27686_25_gram881_run0_eq (box27686_25_gram881_run32_eq)

def box27686_25_gram881 : Tree 12 := .close 54 0x63b996b898b6b376b3756375b79475a3b78386739853954363729562853282a15471a3715371437182719731762173216321914021309610321082a761a5617587a375a392a352a390a3a2735273a1732173a073a653914363726072763271327032a3716371537143717031
private theorem box27686_25_gram881_checked : box27686_25_gram881.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram880_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram881_run (by decide +kernel)

private def box27686_25_gram882_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram880_right.bind (run row27686Orientation.signs 32 0x81b6b176b193b781b371b176b1939143b162b781437186217621b265b193b5739143b16276328132713243712130321043a763756175b79487a375a382735273713282a1a471a37153719731762191402130321087a375a3b78321737132a371))).map Grid.toRows)
private def box27686_25_gram882_run0 : Option (Grid 12) := box27686_25_gram882_run0Rows.map Grid.ofRows
private theorem box27686_25_gram882_run0_eq : (box27686_25_gram880_right.bind (run row27686Orientation.signs 32 0x81b6b176b193b781b371b176b1939143b162b781437186217621b265b193b5739143b16276328132713243712130321043a763756175b79487a375a382735273713282a1a471a37153719731762191402130321087a375a3b78321737132a371)) = box27686_25_gram882_run0 := by decide +kernel

private def box27686_25_gram882_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram882_run0.bind (run row27686Orientation.signs 16 0x81b6b176b193b781b371b176b1939143b162b781437186217621b265b193b573))).map Grid.toRows)
private def box27686_25_gram882_run32 : Option (Grid 12) := box27686_25_gram882_run32Rows.map Grid.ofRows
private theorem box27686_25_gram882_run32_eq : (box27686_25_gram882_run0.bind (run row27686Orientation.signs 16 0x81b6b176b193b781b371b176b1939143b162b781437186217621b265b193b573)) = box27686_25_gram882_run32 := by decide +kernel

private theorem box27686_25_gram882_run : box27686_25_gram880_right.bind (run row27686Orientation.signs 48 0x81b6b176b193b781b371b176b1939143b162b781437186217621b265b193b5739143b16276328132713243712130321043a763756175b79487a375a382735273713282a1a471a37153719731762191402130321087a375a3b78321737132a371) = box27686_25_gram882_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x81b6b176b193b781b371b176b1939143b162b781437186217621b265b193b5739143b16276328132713243712130321043a763756175b79487a375a382735273713282a1a471a37153719731762191402130321087a375a3b78321737132a371 box27686_25_gram882_run0_eq (box27686_25_gram882_run32_eq)

def box27686_25_gram882 : Tree 12 := .close 48 0x81b6b176b193b781b371b176b1939143b162b781437186217621b265b193b5739143b16276328132713243712130321043a763756175b79487a375a382735273713282a1a471a37153719731762191402130321087a375a3b78321737132a371
private theorem box27686_25_gram882_checked : box27686_25_gram882.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram880_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram882_run (by decide +kernel)

def box27686_25_gram880 : Tree 12 := .split 42 0xa940617575a390a353714031a94075a353714371a0314031a021321043a775a3a27321737132a471a37153714371762173212130321043a76175a97475a32173a073713287a1a45197317621a321732121303210 3 7 (9061547048744) box27686_25_gram881 box27686_25_gram882
private theorem box27686_25_gram880_checked : box27686_25_gram880.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram872_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram880_run box27686_25_gram880_left_eq box27686_25_gram880_right_eq box27686_25_gram881_checked box27686_25_gram882_checked

def box27686_25_gram872 : Tree 12 := .split 30 0x2130321021737632732163212130321021732130321021736152213032105273217376535371954192302130632032102173607275a1547170312130 1 10 (132396995613964) box27686_25_gram873 box27686_25_gram880
theorem box27686_25_gram872_checked : box27686_25_gram872.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram826_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram872_run box27686_25_gram872_left_eq box27686_25_gram872_right_eq box27686_25_gram873_checked box27686_25_gram880_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
