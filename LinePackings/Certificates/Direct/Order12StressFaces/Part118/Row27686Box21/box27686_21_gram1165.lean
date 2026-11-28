module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box21.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box21.Bounds

/-! # Gram checks for row 27686 on coherence interval 21

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_21_gram1165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1164_left.bind (run row27686Orientation.signs 3 0x87a3a273a371))).map Grid.toRows)
private def box27686_21_gram1165_run0 : Option (Grid 12) := box27686_21_gram1165_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1165_run0_eq : (box27686_21_gram1164_left.bind (run row27686Orientation.signs 3 0x87a3a273a371)) = box27686_21_gram1165_run0 := by decide +kernel

private theorem box27686_21_gram1165_run : box27686_21_gram1164_left.bind (run row27686Orientation.signs 3 0x87a3a273a371) = box27686_21_gram1165_run0 :=
  box27686_21_gram1165_run0_eq

private def box27686_21_gram1165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1165_run0 0 0 1 10 (104969822908416) false).map Grid.toRows)
private def box27686_21_gram1165_left : Option (Grid 12) := box27686_21_gram1165_leftRows.map Grid.ofRows
private theorem box27686_21_gram1165_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1165_run0 0 0 1 10 (104969822908416) false = box27686_21_gram1165_left := by decide +kernel

private def box27686_21_gram1165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1165_run0 0 0 1 10 (104969822908416) true).map Grid.toRows)
private def box27686_21_gram1165_right : Option (Grid 12) := box27686_21_gram1165_rightRows.map Grid.ofRows
private theorem box27686_21_gram1165_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1165_run0 0 0 1 10 (104969822908416) true = box27686_21_gram1165_right := by decide +kernel

private def box27686_21_gram1166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1165_left.bind (run row27686Orientation.signs 3 0x43a775a1a471))).map Grid.toRows)
private def box27686_21_gram1166_run0 : Option (Grid 12) := box27686_21_gram1166_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1166_run0_eq : (box27686_21_gram1165_left.bind (run row27686Orientation.signs 3 0x43a775a1a471)) = box27686_21_gram1166_run0 := by decide +kernel

private theorem box27686_21_gram1166_run : box27686_21_gram1165_left.bind (run row27686Orientation.signs 3 0x43a775a1a471) = box27686_21_gram1166_run0 :=
  box27686_21_gram1166_run0_eq

private def box27686_21_gram1166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1166_run0 0 0 3 7 (106995350528191) false).map Grid.toRows)
private def box27686_21_gram1166_left : Option (Grid 12) := box27686_21_gram1166_leftRows.map Grid.ofRows
private theorem box27686_21_gram1166_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1166_run0 0 0 3 7 (106995350528191) false = box27686_21_gram1166_left := by decide +kernel

private def box27686_21_gram1166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1166_run0 0 0 3 7 (106995350528191) true).map Grid.toRows)
private def box27686_21_gram1166_right : Option (Grid 12) := box27686_21_gram1166_rightRows.map Grid.ofRows
private theorem box27686_21_gram1166_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1166_run0 0 0 3 7 (106995350528191) true = box27686_21_gram1166_right := by decide +kernel

private def box27686_21_gram1167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1166_left.bind (run row27686Orientation.signs 22 0x76536472637298407653637284a042a0217380737653637287a1403184903270a0738073a371537143717031))).map Grid.toRows)
private def box27686_21_gram1167_run0 : Option (Grid 12) := box27686_21_gram1167_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1167_run0_eq : (box27686_21_gram1166_left.bind (run row27686Orientation.signs 22 0x76536472637298407653637284a042a0217380737653637287a1403184903270a0738073a371537143717031)) = box27686_21_gram1167_run0 := by decide +kernel

private theorem box27686_21_gram1167_run : box27686_21_gram1166_left.bind (run row27686Orientation.signs 22 0x76536472637298407653637284a042a0217380737653637287a1403184903270a0738073a371537143717031) = box27686_21_gram1167_run0 :=
  box27686_21_gram1167_run0_eq

private def box27686_21_gram1167_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1167_run0 0 0 1 7 (-42097578060087) false).map Grid.toRows)
private def box27686_21_gram1167_left : Option (Grid 12) := box27686_21_gram1167_leftRows.map Grid.ofRows
private theorem box27686_21_gram1167_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1167_run0 0 0 1 7 (-42097578060087) false = box27686_21_gram1167_left := by decide +kernel

private def box27686_21_gram1167_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1167_run0 0 0 1 7 (-42097578060087) true).map Grid.toRows)
private def box27686_21_gram1167_right : Option (Grid 12) := box27686_21_gram1167_rightRows.map Grid.ofRows
private theorem box27686_21_gram1167_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1167_run0 0 0 1 7 (-42097578060087) true = box27686_21_gram1167_right := by decide +kernel

private def box27686_21_gram1168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1167_left.bind (run row27686Orientation.signs 32 0x8462648086b996b88673827364539843769296726472635287a152a154715371527142719731873184a092a082a042a021a063703270a94084938193a9839783a07380737653914390436372a072607275a1a471a371637153714371a27132717031))).map Grid.toRows)
private def box27686_21_gram1168_run0 : Option (Grid 12) := box27686_21_gram1168_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1168_run0_eq : (box27686_21_gram1167_left.bind (run row27686Orientation.signs 32 0x8462648086b996b88673827364539843769296726472635287a152a154715371527142719731873184a092a082a042a021a063703270a94084938193a9839783a07380737653914390436372a072607275a1a471a371637153714371a27132717031)) = box27686_21_gram1168_run0 := by decide +kernel

private def box27686_21_gram1168_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1168_run0.bind (run row27686Orientation.signs 17 0x8462648086b996b88673827364539843769296726472635287a152a1547153715271))).map Grid.toRows)
private def box27686_21_gram1168_run32 : Option (Grid 12) := box27686_21_gram1168_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1168_run32_eq : (box27686_21_gram1168_run0.bind (run row27686Orientation.signs 17 0x8462648086b996b88673827364539843769296726472635287a152a1547153715271)) = box27686_21_gram1168_run32 := by decide +kernel

private theorem box27686_21_gram1168_run : box27686_21_gram1167_left.bind (run row27686Orientation.signs 49 0x8462648086b996b88673827364539843769296726472635287a152a154715371527142719731873184a092a082a042a021a063703270a94084938193a9839783a07380737653914390436372a072607275a1a471a371637153714371a27132717031) = box27686_21_gram1168_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x8462648086b996b88673827364539843769296726472635287a152a154715371527142719731873184a092a082a042a021a063703270a94084938193a9839783a07380737653914390436372a072607275a1a471a371637153714371a27132717031 box27686_21_gram1168_run0_eq (box27686_21_gram1168_run32_eq)

def box27686_21_gram1168 : Tree 12 := .close 49 0x8462648086b996b88673827364539843769296726472635287a152a154715371527142719731873184a092a082a042a021a063703270a94084938193a9839783a07380737653914390436372a072607275a1a471a371637153714371a27132717031
private theorem box27686_21_gram1168_checked : box27686_21_gram1168.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1167_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1168_run (by decide +kernel)

private def box27686_21_gram1169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1167_right.bind (run row27686Orientation.signs 32 0x84626471762182a06480612086b996b86084827321738073984376929672647287a14271973184a092a042a021a03270a940864042a784938193a983a073807364539143a0726072a4715471a371637153714371a2717031))).map Grid.toRows)
private def box27686_21_gram1169_run0 : Option (Grid 12) := box27686_21_gram1169_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1169_run0_eq : (box27686_21_gram1167_right.bind (run row27686Orientation.signs 32 0x84626471762182a06480612086b996b86084827321738073984376929672647287a14271973184a092a042a021a03270a940864042a784938193a983a073807364539143a0726072a4715471a371637153714371a2717031)) = box27686_21_gram1169_run0 := by decide +kernel

private def box27686_21_gram1169_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1169_run0.bind (run row27686Orientation.signs 12 0x84626471762182a06480612086b996b86084827321738073))).map Grid.toRows)
private def box27686_21_gram1169_run32 : Option (Grid 12) := box27686_21_gram1169_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1169_run32_eq : (box27686_21_gram1169_run0.bind (run row27686Orientation.signs 12 0x84626471762182a06480612086b996b86084827321738073)) = box27686_21_gram1169_run32 := by decide +kernel

private theorem box27686_21_gram1169_run : box27686_21_gram1167_right.bind (run row27686Orientation.signs 44 0x84626471762182a06480612086b996b86084827321738073984376929672647287a14271973184a092a042a021a03270a940864042a784938193a983a073807364539143a0726072a4715471a371637153714371a2717031) = box27686_21_gram1169_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x84626471762182a06480612086b996b86084827321738073984376929672647287a14271973184a092a042a021a03270a940864042a784938193a983a073807364539143a0726072a4715471a371637153714371a2717031 box27686_21_gram1169_run0_eq (box27686_21_gram1169_run32_eq)

def box27686_21_gram1169 : Tree 12 := .close 44 0x84626471762182a06480612086b996b86084827321738073984376929672647287a14271973184a092a042a021a03270a940864042a784938193a983a073807364539143a0726072a4715471a371637153714371a2717031
private theorem box27686_21_gram1169_checked : box27686_21_gram1169.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1167_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1169_run (by decide +kernel)

def box27686_21_gram1167 : Tree 12 := .split 22 0x76536472637298407653637284a042a0217380737653637287a1403184903270a0738073a371537143717031 1 7 (-42097578060087) box27686_21_gram1168 box27686_21_gram1169
private theorem box27686_21_gram1167_checked : box27686_21_gram1167.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1166_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1167_run box27686_21_gram1167_left_eq box27686_21_gram1167_right_eq box27686_21_gram1168_checked box27686_21_gram1169_checked

private def box27686_21_gram1170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1166_right.bind (run row27686Orientation.signs 31 0x97836472637284a042a021a09840817380737653637287a184a0a271403121a08490327043a7a2732173a073807376536372a072a3715371437132717031))).map Grid.toRows)
private def box27686_21_gram1170_run0 : Option (Grid 12) := box27686_21_gram1170_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1170_run0_eq : (box27686_21_gram1166_right.bind (run row27686Orientation.signs 31 0x97836472637284a042a021a09840817380737653637287a184a0a271403121a08490327043a7a2732173a073807376536372a072a3715371437132717031)) = box27686_21_gram1170_run0 := by decide +kernel

private theorem box27686_21_gram1170_run : box27686_21_gram1166_right.bind (run row27686Orientation.signs 31 0x97836472637284a042a021a09840817380737653637287a184a0a271403121a08490327043a7a2732173a073807376536372a072a3715371437132717031) = box27686_21_gram1170_run0 :=
  box27686_21_gram1170_run0_eq

private def box27686_21_gram1170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1170_run0 0 0 1 7 (-42097578060087) false).map Grid.toRows)
private def box27686_21_gram1170_left : Option (Grid 12) := box27686_21_gram1170_leftRows.map Grid.ofRows
private theorem box27686_21_gram1170_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1170_run0 0 0 1 7 (-42097578060087) false = box27686_21_gram1170_left := by decide +kernel

private def box27686_21_gram1170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1170_run0 0 0 1 7 (-42097578060087) true).map Grid.toRows)
private def box27686_21_gram1170_right : Option (Grid 12) := box27686_21_gram1170_rightRows.map Grid.ofRows
private theorem box27686_21_gram1170_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1170_run0 0 0 1 7 (-42097578060087) true = box27686_21_gram1170_right := by decide +kernel

private def box27686_21_gram1171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1170_left.bind (run row27686Orientation.signs 32 0x864264326471427182617680648086b963b960a996b8b398867382739843769296726352615287a152a15271973184a092a082a021a03270a94084938193a9838173a073807391439043a072607287a175a1a471a371637153714371a27132717031))).map Grid.toRows)
private def box27686_21_gram1171_run0 : Option (Grid 12) := box27686_21_gram1171_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1171_run0_eq : (box27686_21_gram1170_left.bind (run row27686Orientation.signs 32 0x864264326471427182617680648086b963b960a996b8b398867382739843769296726352615287a152a15271973184a092a082a021a03270a94084938193a9838173a073807391439043a072607287a175a1a471a371637153714371a27132717031)) = box27686_21_gram1171_run0 := by decide +kernel

private def box27686_21_gram1171_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1171_run0.bind (run row27686Orientation.signs 17 0x864264326471427182617680648086b963b960a996b8b39886738273984376929672))).map Grid.toRows)
private def box27686_21_gram1171_run32 : Option (Grid 12) := box27686_21_gram1171_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1171_run32_eq : (box27686_21_gram1171_run0.bind (run row27686Orientation.signs 17 0x864264326471427182617680648086b963b960a996b8b39886738273984376929672)) = box27686_21_gram1171_run32 := by decide +kernel

private theorem box27686_21_gram1171_run : box27686_21_gram1170_left.bind (run row27686Orientation.signs 49 0x864264326471427182617680648086b963b960a996b8b398867382739843769296726352615287a152a15271973184a092a082a021a03270a94084938193a9838173a073807391439043a072607287a175a1a471a371637153714371a27132717031) = box27686_21_gram1171_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x864264326471427182617680648086b963b960a996b8b398867382739843769296726352615287a152a15271973184a092a082a021a03270a94084938193a9838173a073807391439043a072607287a175a1a471a371637153714371a27132717031 box27686_21_gram1171_run0_eq (box27686_21_gram1171_run32_eq)

def box27686_21_gram1171 : Tree 12 := .close 49 0x864264326471427182617680648086b963b960a996b8b398867382739843769296726352615287a152a15271973184a092a082a021a03270a94084938193a9838173a073807391439043a072607287a175a1a471a371637153714371a27132717031
private theorem box27686_21_gram1171_checked : box27686_21_gram1171.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1170_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1171_run (by decide +kernel)

private def box27686_21_gram1172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1170_right.bind (run row27686Orientation.signs 32 0x86426471427182618621762184a082a021a0648086b996b861758073984376929672615287a1a27152719731403184a092a042a021a0a940864043a742a784938193a983a0738073645391439043a072607287a175a1a4715471a371637153714371a2717031))).map Grid.toRows)
private def box27686_21_gram1172_run0 : Option (Grid 12) := box27686_21_gram1172_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1172_run0_eq : (box27686_21_gram1170_right.bind (run row27686Orientation.signs 32 0x86426471427182618621762184a082a021a0648086b996b861758073984376929672615287a1a27152719731403184a092a042a021a0a940864043a742a784938193a983a0738073645391439043a072607287a175a1a4715471a371637153714371a2717031)) = box27686_21_gram1172_run0 := by decide +kernel

private def box27686_21_gram1172_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1172_run0.bind (run row27686Orientation.signs 19 0x86426471427182618621762184a082a021a0648086b996b861758073984376929672615287a1))).map Grid.toRows)
private def box27686_21_gram1172_run32 : Option (Grid 12) := box27686_21_gram1172_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1172_run32_eq : (box27686_21_gram1172_run0.bind (run row27686Orientation.signs 19 0x86426471427182618621762184a082a021a0648086b996b861758073984376929672615287a1)) = box27686_21_gram1172_run32 := by decide +kernel

private theorem box27686_21_gram1172_run : box27686_21_gram1170_right.bind (run row27686Orientation.signs 51 0x86426471427182618621762184a082a021a0648086b996b861758073984376929672615287a1a27152719731403184a092a042a021a0a940864043a742a784938193a983a0738073645391439043a072607287a175a1a4715471a371637153714371a2717031) = box27686_21_gram1172_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x86426471427182618621762184a082a021a0648086b996b861758073984376929672615287a1a27152719731403184a092a042a021a0a940864043a742a784938193a983a0738073645391439043a072607287a175a1a4715471a371637153714371a2717031 box27686_21_gram1172_run0_eq (box27686_21_gram1172_run32_eq)

def box27686_21_gram1172 : Tree 12 := .close 51 0x86426471427182618621762184a082a021a0648086b996b861758073984376929672615287a1a27152719731403184a092a042a021a0a940864043a742a784938193a983a0738073645391439043a072607287a175a1a4715471a371637153714371a2717031
private theorem box27686_21_gram1172_checked : box27686_21_gram1172.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1170_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1172_run (by decide +kernel)

def box27686_21_gram1170 : Tree 12 := .split 31 0x97836472637284a042a021a09840817380737653637287a184a0a271403121a08490327043a7a2732173a073807376536372a072a3715371437132717031 1 7 (-42097578060087) box27686_21_gram1171 box27686_21_gram1172
private theorem box27686_21_gram1170_checked : box27686_21_gram1170.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1166_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1170_run box27686_21_gram1170_left_eq box27686_21_gram1170_right_eq box27686_21_gram1171_checked box27686_21_gram1172_checked

def box27686_21_gram1166 : Tree 12 := .split 3 0x43a775a1a471 3 7 (106995350528191) box27686_21_gram1167 box27686_21_gram1170
private theorem box27686_21_gram1166_checked : box27686_21_gram1166.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1165_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1166_run box27686_21_gram1166_left_eq box27686_21_gram1166_right_eq box27686_21_gram1167_checked box27686_21_gram1170_checked

private def box27686_21_gram1173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1165_right.bind (run row27686Orientation.signs 6 0x403143a787a175a154a1a471))).map Grid.toRows)
private def box27686_21_gram1173_run0 : Option (Grid 12) := box27686_21_gram1173_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1173_run0_eq : (box27686_21_gram1165_right.bind (run row27686Orientation.signs 6 0x403143a787a175a154a1a471)) = box27686_21_gram1173_run0 := by decide +kernel

private theorem box27686_21_gram1173_run : box27686_21_gram1165_right.bind (run row27686Orientation.signs 6 0x403143a787a175a154a1a471) = box27686_21_gram1173_run0 :=
  box27686_21_gram1173_run0_eq

private def box27686_21_gram1173_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1173_run0 0 0 3 7 (106995350528191) false).map Grid.toRows)
private def box27686_21_gram1173_left : Option (Grid 12) := box27686_21_gram1173_leftRows.map Grid.ofRows
private theorem box27686_21_gram1173_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1173_run0 0 0 3 7 (106995350528191) false = box27686_21_gram1173_left := by decide +kernel

private def box27686_21_gram1173_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1173_run0 0 0 3 7 (106995350528191) true).map Grid.toRows)
private def box27686_21_gram1173_right : Option (Grid 12) := box27686_21_gram1173_rightRows.map Grid.ofRows
private theorem box27686_21_gram1173_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1173_run0 0 0 3 7 (106995350528191) true = box27686_21_gram1173_right := by decide +kernel

private def box27686_21_gram1174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1173_left.bind (run row27686Orientation.signs 19 0x98407653637284a0213084934031327043a732a7a073807376536372a072a371537143717031))).map Grid.toRows)
private def box27686_21_gram1174_run0 : Option (Grid 12) := box27686_21_gram1174_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1174_run0_eq : (box27686_21_gram1173_left.bind (run row27686Orientation.signs 19 0x98407653637284a0213084934031327043a732a7a073807376536372a072a371537143717031)) = box27686_21_gram1174_run0 := by decide +kernel

private theorem box27686_21_gram1174_run : box27686_21_gram1173_left.bind (run row27686Orientation.signs 19 0x98407653637284a0213084934031327043a732a7a073807376536372a072a371537143717031) = box27686_21_gram1174_run0 :=
  box27686_21_gram1174_run0_eq

private def box27686_21_gram1174_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1174_run0 0 0 1 7 (-42097578060087) false).map Grid.toRows)
private def box27686_21_gram1174_left : Option (Grid 12) := box27686_21_gram1174_leftRows.map Grid.ofRows
private theorem box27686_21_gram1174_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1174_run0 0 0 1 7 (-42097578060087) false = box27686_21_gram1174_left := by decide +kernel

private def box27686_21_gram1174_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1174_run0 0 0 1 7 (-42097578060087) true).map Grid.toRows)
private def box27686_21_gram1174_right : Option (Grid 12) := box27686_21_gram1174_rightRows.map Grid.ofRows
private theorem box27686_21_gram1174_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1174_run0 0 0 1 7 (-42097578060087) true = box27686_21_gram1174_right := by decide +kernel

private def box27686_21_gram1175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1174_left.bind (run row27686Orientation.signs 32 0x2186867561758573827387a185717621213086b996b861a586738173a653984376929672635287a15371974184a092a03270a94032a78193a9835273a0738073914390436372a07275a1a471a371637153714371a2717031))).map Grid.toRows)
private def box27686_21_gram1175_run0 : Option (Grid 12) := box27686_21_gram1175_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1175_run0_eq : (box27686_21_gram1174_left.bind (run row27686Orientation.signs 32 0x2186867561758573827387a185717621213086b996b861a586738173a653984376929672635287a15371974184a092a03270a94032a78193a9835273a0738073914390436372a07275a1a471a371637153714371a2717031)) = box27686_21_gram1175_run0 := by decide +kernel

private def box27686_21_gram1175_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1175_run0.bind (run row27686Orientation.signs 12 0x2186867561758573827387a185717621213086b996b861a5))).map Grid.toRows)
private def box27686_21_gram1175_run32 : Option (Grid 12) := box27686_21_gram1175_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1175_run32_eq : (box27686_21_gram1175_run0.bind (run row27686Orientation.signs 12 0x2186867561758573827387a185717621213086b996b861a5)) = box27686_21_gram1175_run32 := by decide +kernel

private theorem box27686_21_gram1175_run : box27686_21_gram1174_left.bind (run row27686Orientation.signs 44 0x2186867561758573827387a185717621213086b996b861a586738173a653984376929672635287a15371974184a092a03270a94032a78193a9835273a0738073914390436372a07275a1a471a371637153714371a2717031) = box27686_21_gram1175_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x2186867561758573827387a185717621213086b996b861a586738173a653984376929672635287a15371974184a092a03270a94032a78193a9835273a0738073914390436372a07275a1a471a371637153714371a2717031 box27686_21_gram1175_run0_eq (box27686_21_gram1175_run32_eq)

def box27686_21_gram1175 : Tree 12 := .close 44 0x2186867561758573827387a185717621213086b996b861a586738173a653984376929672635287a15371974184a092a03270a94032a78193a9835273a0738073914390436372a07275a1a471a371637153714371a2717031
private theorem box27686_21_gram1175_checked : box27686_21_gram1175.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1174_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1175_run (by decide +kernel)

private def box27686_21_gram1176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1174_right.bind (run row27686Orientation.signs 32 0x98b6967586759753984395418621762184a082a0213021a761a597838573a2738073a653914363525371527132702130632043a732a721a787a3a072607275a1a4715471a3714371a2717031))).map Grid.toRows)
private def box27686_21_gram1176_run0 : Option (Grid 12) := box27686_21_gram1176_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1176_run0_eq : (box27686_21_gram1174_right.bind (run row27686Orientation.signs 32 0x98b6967586759753984395418621762184a082a0213021a761a597838573a2738073a653914363525371527132702130632043a732a721a787a3a072607275a1a4715471a3714371a2717031)) = box27686_21_gram1176_run0 := by decide +kernel

private def box27686_21_gram1176_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1176_run0.bind (run row27686Orientation.signs 6 0x98b696758675975398439541))).map Grid.toRows)
private def box27686_21_gram1176_run32 : Option (Grid 12) := box27686_21_gram1176_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1176_run32_eq : (box27686_21_gram1176_run0.bind (run row27686Orientation.signs 6 0x98b696758675975398439541)) = box27686_21_gram1176_run32 := by decide +kernel

private theorem box27686_21_gram1176_run : box27686_21_gram1174_right.bind (run row27686Orientation.signs 38 0x98b6967586759753984395418621762184a082a0213021a761a597838573a2738073a653914363525371527132702130632043a732a721a787a3a072607275a1a4715471a3714371a2717031) = box27686_21_gram1176_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x98b6967586759753984395418621762184a082a0213021a761a597838573a2738073a653914363525371527132702130632043a732a721a787a3a072607275a1a4715471a3714371a2717031 box27686_21_gram1176_run0_eq (box27686_21_gram1176_run32_eq)

def box27686_21_gram1176 : Tree 12 := .close 38 0x98b6967586759753984395418621762184a082a0213021a761a597838573a2738073a653914363525371527132702130632043a732a721a787a3a072607275a1a4715471a3714371a2717031
private theorem box27686_21_gram1176_checked : box27686_21_gram1176.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1174_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1176_run (by decide +kernel)

def box27686_21_gram1174 : Tree 12 := .split 19 0x98407653637284a0213084934031327043a732a7a073807376536372a072a371537143717031 1 7 (-42097578060087) box27686_21_gram1175 box27686_21_gram1176
private theorem box27686_21_gram1174_checked : box27686_21_gram1174.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1173_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1174_run box27686_21_gram1174_left_eq box27686_21_gram1174_right_eq box27686_21_gram1175_checked box27686_21_gram1176_checked

private def box27686_21_gram1177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1173_right.bind (run row27686Orientation.signs 32 0x862186b996b8967561758621762161a5a62182a098407653615252a19571a271954184a0213063208493978352739143403198a03270a94043a732a7a0738073a0726072a371537143717031))).map Grid.toRows)
private def box27686_21_gram1177_run0 : Option (Grid 12) := box27686_21_gram1177_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1177_run0_eq : (box27686_21_gram1173_right.bind (run row27686Orientation.signs 32 0x862186b996b8967561758621762161a5a62182a098407653615252a19571a271954184a0213063208493978352739143403198a03270a94043a732a7a0738073a0726072a371537143717031)) = box27686_21_gram1177_run0 := by decide +kernel

private def box27686_21_gram1177_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1177_run0.bind (run row27686Orientation.signs 6 0x862186b996b8967561758621))).map Grid.toRows)
private def box27686_21_gram1177_run32 : Option (Grid 12) := box27686_21_gram1177_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1177_run32_eq : (box27686_21_gram1177_run0.bind (run row27686Orientation.signs 6 0x862186b996b8967561758621)) = box27686_21_gram1177_run32 := by decide +kernel

private theorem box27686_21_gram1177_run : box27686_21_gram1173_right.bind (run row27686Orientation.signs 38 0x862186b996b8967561758621762161a5a62182a098407653615252a19571a271954184a0213063208493978352739143403198a03270a94043a732a7a0738073a0726072a371537143717031) = box27686_21_gram1177_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x862186b996b8967561758621762161a5a62182a098407653615252a19571a271954184a0213063208493978352739143403198a03270a94043a732a7a0738073a0726072a371537143717031 box27686_21_gram1177_run0_eq (box27686_21_gram1177_run32_eq)

def box27686_21_gram1177 : Tree 12 := .close 38 0x862186b996b8967561758621762161a5a62182a098407653615252a19571a271954184a0213063208493978352739143403198a03270a94043a732a7a0738073a0726072a371537143717031
private theorem box27686_21_gram1177_checked : box27686_21_gram1177.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1173_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1177_run (by decide +kernel)

def box27686_21_gram1173 : Tree 12 := .split 6 0x403143a787a175a154a1a471 3 7 (106995350528191) box27686_21_gram1174 box27686_21_gram1177
private theorem box27686_21_gram1173_checked : box27686_21_gram1173.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1165_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1173_run box27686_21_gram1173_left_eq box27686_21_gram1173_right_eq box27686_21_gram1174_checked box27686_21_gram1177_checked

def box27686_21_gram1165 : Tree 12 := .split 3 0x87a3a273a371 1 10 (104969822908416) box27686_21_gram1166 box27686_21_gram1173
theorem box27686_21_gram1165_checked : box27686_21_gram1165.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1164_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1165_run box27686_21_gram1165_left_eq box27686_21_gram1165_right_eq box27686_21_gram1166_checked box27686_21_gram1173_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
