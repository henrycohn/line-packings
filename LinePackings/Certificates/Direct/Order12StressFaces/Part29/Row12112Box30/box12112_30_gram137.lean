module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box30.Bounds

/-! # Gram checks for row 12112 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_30_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram123_right.bind (run row12112Orientation.signs 3 0xb16565326132))).map Grid.toRows)
private def box12112_30_gram137_run0 : Option (Grid 12) := box12112_30_gram137_run0Rows.map Grid.ofRows
private theorem box12112_30_gram137_run0_eq : (box12112_30_gram123_right.bind (run row12112Orientation.signs 3 0xb16565326132)) = box12112_30_gram137_run0 := by decide +kernel

private theorem box12112_30_gram137_run : box12112_30_gram123_right.bind (run row12112Orientation.signs 3 0xb16565326132) = box12112_30_gram137_run0 :=
  box12112_30_gram137_run0_eq

private def box12112_30_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram137_run0 0 0 2 8 (-149625240865760) false).map Grid.toRows)
private def box12112_30_gram137_left : Option (Grid 12) := box12112_30_gram137_leftRows.map Grid.ofRows
private theorem box12112_30_gram137_left_eq : splitChild? row12112Orientation.signs box12112_30_gram137_run0 0 0 2 8 (-149625240865760) false = box12112_30_gram137_left := by decide +kernel

private def box12112_30_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram137_run0 0 0 2 8 (-149625240865760) true).map Grid.toRows)
private def box12112_30_gram137_right : Option (Grid 12) := box12112_30_gram137_rightRows.map Grid.ofRows
private theorem box12112_30_gram137_right_eq : splitChild? row12112Orientation.signs box12112_30_gram137_run0 0 0 2 8 (-149625240865760) true = box12112_30_gram137_right := by decide +kernel

private def box12112_30_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram137_left.bind (run row12112Orientation.signs 2 0xa2857283))).map Grid.toRows)
private def box12112_30_gram138_run0 : Option (Grid 12) := box12112_30_gram138_run0Rows.map Grid.ofRows
private theorem box12112_30_gram138_run0_eq : (box12112_30_gram137_left.bind (run row12112Orientation.signs 2 0xa2857283)) = box12112_30_gram138_run0 := by decide +kernel

private theorem box12112_30_gram138_run : box12112_30_gram137_left.bind (run row12112Orientation.signs 2 0xa2857283) = box12112_30_gram138_run0 :=
  box12112_30_gram138_run0_eq

private def box12112_30_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram138_run0 0 0 2 3 (35853926302227) false).map Grid.toRows)
private def box12112_30_gram138_left : Option (Grid 12) := box12112_30_gram138_leftRows.map Grid.ofRows
private theorem box12112_30_gram138_left_eq : splitChild? row12112Orientation.signs box12112_30_gram138_run0 0 0 2 3 (35853926302227) false = box12112_30_gram138_left := by decide +kernel

private def box12112_30_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram138_run0 0 0 2 3 (35853926302227) true).map Grid.toRows)
private def box12112_30_gram138_right : Option (Grid 12) := box12112_30_gram138_rightRows.map Grid.ofRows
private theorem box12112_30_gram138_right_eq : splitChild? row12112Orientation.signs box12112_30_gram138_run0 0 0 2 3 (35853926302227) true = box12112_30_gram138_right := by decide +kernel

private def box12112_30_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram138_left.bind (run row12112Orientation.signs 7 0x9172928686528632653271322130))).map Grid.toRows)
private def box12112_30_gram139_run0 : Option (Grid 12) := box12112_30_gram139_run0Rows.map Grid.ofRows
private theorem box12112_30_gram139_run0_eq : (box12112_30_gram138_left.bind (run row12112Orientation.signs 7 0x9172928686528632653271322130)) = box12112_30_gram139_run0 := by decide +kernel

private theorem box12112_30_gram139_run : box12112_30_gram138_left.bind (run row12112Orientation.signs 7 0x9172928686528632653271322130) = box12112_30_gram139_run0 :=
  box12112_30_gram139_run0_eq

private def box12112_30_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram139_run0 0 0 3 6 (-30983639790632) false).map Grid.toRows)
private def box12112_30_gram139_left : Option (Grid 12) := box12112_30_gram139_leftRows.map Grid.ofRows
private theorem box12112_30_gram139_left_eq : splitChild? row12112Orientation.signs box12112_30_gram139_run0 0 0 3 6 (-30983639790632) false = box12112_30_gram139_left := by decide +kernel

private def box12112_30_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram139_run0 0 0 3 6 (-30983639790632) true).map Grid.toRows)
private def box12112_30_gram139_right : Option (Grid 12) := box12112_30_gram139_rightRows.map Grid.ofRows
private theorem box12112_30_gram139_right_eq : splitChild? row12112Orientation.signs box12112_30_gram139_run0 0 0 3 6 (-30983639790632) true = box12112_30_gram139_right := by decide +kernel

private def box12112_30_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram139_left.bind (run row12112Orientation.signs 3 0x506261326032))).map Grid.toRows)
private def box12112_30_gram140_run0 : Option (Grid 12) := box12112_30_gram140_run0Rows.map Grid.ofRows
private theorem box12112_30_gram140_run0_eq : (box12112_30_gram139_left.bind (run row12112Orientation.signs 3 0x506261326032)) = box12112_30_gram140_run0 := by decide +kernel

private theorem box12112_30_gram140_run : box12112_30_gram139_left.bind (run row12112Orientation.signs 3 0x506261326032) = box12112_30_gram140_run0 :=
  box12112_30_gram140_run0_eq

private def box12112_30_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram140_run0 0 0 2 8 (-154613571705922) false).map Grid.toRows)
private def box12112_30_gram140_left : Option (Grid 12) := box12112_30_gram140_leftRows.map Grid.ofRows
private theorem box12112_30_gram140_left_eq : splitChild? row12112Orientation.signs box12112_30_gram140_run0 0 0 2 8 (-154613571705922) false = box12112_30_gram140_left := by decide +kernel

private def box12112_30_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram140_run0 0 0 2 8 (-154613571705922) true).map Grid.toRows)
private def box12112_30_gram140_right : Option (Grid 12) := box12112_30_gram140_rightRows.map Grid.ofRows
private theorem box12112_30_gram140_right_eq : splitChild? row12112Orientation.signs box12112_30_gram140_run0 0 0 2 8 (-154613571705922) true = box12112_30_gram140_right := by decide +kernel

private def box12112_30_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram140_left.bind (run row12112Orientation.signs 32 0x4263643240819071423143214398a3b79176a194a9849783426343214263816343218490439861974296936590659783b2639582b3726481408192718490713270324081907140314398619791767285936590659783b263816395827582713270328491439192719071619791767285936581639582753265327132927161979286b3769176a285768372835382508286328032))).map Grid.toRows)
private def box12112_30_gram141_run0 : Option (Grid 12) := box12112_30_gram141_run0Rows.map Grid.ofRows
private theorem box12112_30_gram141_run0_eq : (box12112_30_gram140_left.bind (run row12112Orientation.signs 32 0x4263643240819071423143214398a3b79176a194a9849783426343214263816343218490439861974296936590659783b2639582b3726481408192718490713270324081907140314398619791767285936590659783b263816395827582713270328491439192719071619791767285936581639582753265327132927161979286b3769176a285768372835382508286328032)) = box12112_30_gram141_run0 := by decide +kernel

private def box12112_30_gram141_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram141_run0.bind (run row12112Orientation.signs 32 0x4263643240819071423143214398a3b79176a194a9849783426343214263816343218490439861974296936590659783b2639582b372648140819271849071327032408190714031439861979176728593659065))).map Grid.toRows)
private def box12112_30_gram141_run32 : Option (Grid 12) := box12112_30_gram141_run32Rows.map Grid.ofRows
private theorem box12112_30_gram141_run32_eq : (box12112_30_gram141_run0.bind (run row12112Orientation.signs 32 0x4263643240819071423143214398a3b79176a194a9849783426343214263816343218490439861974296936590659783b2639582b372648140819271849071327032408190714031439861979176728593659065)) = box12112_30_gram141_run32 := by decide +kernel

private def box12112_30_gram141_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram141_run32.bind (run row12112Orientation.signs 10 0x4263643240819071423143214398a3b79176a194))).map Grid.toRows)
private def box12112_30_gram141_run64 : Option (Grid 12) := box12112_30_gram141_run64Rows.map Grid.ofRows
private theorem box12112_30_gram141_run64_eq : (box12112_30_gram141_run32.bind (run row12112Orientation.signs 10 0x4263643240819071423143214398a3b79176a194)) = box12112_30_gram141_run64 := by decide +kernel

private theorem box12112_30_gram141_run : box12112_30_gram140_left.bind (run row12112Orientation.signs 74 0x4263643240819071423143214398a3b79176a194a9849783426343214263816343218490439861974296936590659783b2639582b3726481408192718490713270324081907140314398619791767285936590659783b263816395827582713270328491439192719071619791767285936581639582753265327132927161979286b3769176a285768372835382508286328032) = box12112_30_gram141_run64 :=
  run_from_eq row12112Orientation.signs 32 42 0x4263643240819071423143214398a3b79176a194a9849783426343214263816343218490439861974296936590659783b2639582b3726481408192718490713270324081907140314398619791767285936590659783b263816395827582713270328491439192719071619791767285936581639582753265327132927161979286b3769176a285768372835382508286328032 box12112_30_gram141_run0_eq (run_from_eq row12112Orientation.signs 32 10 0x4263643240819071423143214398a3b79176a194a9849783426343214263816343218490439861974296936590659783b2639582b372648140819271849071327032408190714031439861979176728593659065 box12112_30_gram141_run32_eq (box12112_30_gram141_run64_eq))

private def box12112_30_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram141_run64 0 0 2 3 (32865149127914) false).map Grid.toRows)
private def box12112_30_gram141_left : Option (Grid 12) := box12112_30_gram141_leftRows.map Grid.ofRows
private theorem box12112_30_gram141_left_eq : splitChild? row12112Orientation.signs box12112_30_gram141_run64 0 0 2 3 (32865149127914) false = box12112_30_gram141_left := by decide +kernel

private def box12112_30_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram141_run64 0 0 2 3 (32865149127914) true).map Grid.toRows)
private def box12112_30_gram141_right : Option (Grid 12) := box12112_30_gram141_rightRows.map Grid.ofRows
private theorem box12112_30_gram141_right_eq : splitChild? row12112Orientation.signs box12112_30_gram141_run64 0 0 2 3 (32865149127914) true = box12112_30_gram141_right := by decide +kernel

private def box12112_30_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram141_left.bind (run row12112Orientation.signs 32 0xa253a243a3724352a3425342a251432154ba51baa1b7b176b1a4a1946194a964b5634263b1635163a653b372a3724372a17276326532b432b132713264814271a341a721432174ba4398a3b7b376b27693656194768364837283b26342638163a25365825382b372a1728632b432813271326132a341a721432184902130))).map Grid.toRows)
private def box12112_30_gram142_run0 : Option (Grid 12) := box12112_30_gram142_run0Rows.map Grid.ofRows
private theorem box12112_30_gram142_run0_eq : (box12112_30_gram141_left.bind (run row12112Orientation.signs 32 0xa253a243a3724352a3425342a251432154ba51baa1b7b176b1a4a1946194a964b5634263b1635163a653b372a3724372a17276326532b432b132713264814271a341a721432174ba4398a3b7b376b27693656194768364837283b26342638163a25365825382b372a1728632b432813271326132a341a721432184902130)) = box12112_30_gram142_run0 := by decide +kernel

private def box12112_30_gram142_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram142_run0.bind (run row12112Orientation.signs 31 0xa253a243a3724352a3425342a251432154ba51baa1b7b176b1a4a1946194a964b5634263b1635163a653b372a3724372a17276326532b432b13271326481))).map Grid.toRows)
private def box12112_30_gram142_run32 : Option (Grid 12) := box12112_30_gram142_run32Rows.map Grid.ofRows
private theorem box12112_30_gram142_run32_eq : (box12112_30_gram142_run0.bind (run row12112Orientation.signs 31 0xa253a243a3724352a3425342a251432154ba51baa1b7b176b1a4a1946194a964b5634263b1635163a653b372a3724372a17276326532b432b13271326481)) = box12112_30_gram142_run32 := by decide +kernel

private theorem box12112_30_gram142_run : box12112_30_gram141_left.bind (run row12112Orientation.signs 63 0xa253a243a3724352a3425342a251432154ba51baa1b7b176b1a4a1946194a964b5634263b1635163a653b372a3724372a17276326532b432b132713264814271a341a721432174ba4398a3b7b376b27693656194768364837283b26342638163a25365825382b372a1728632b432813271326132a341a721432184902130) = box12112_30_gram142_run32 :=
  run_from_eq row12112Orientation.signs 32 31 0xa253a243a3724352a3425342a251432154ba51baa1b7b176b1a4a1946194a964b5634263b1635163a653b372a3724372a17276326532b432b132713264814271a341a721432174ba4398a3b7b376b27693656194768364837283b26342638163a25365825382b372a1728632b432813271326132a341a721432184902130 box12112_30_gram142_run0_eq (box12112_30_gram142_run32_eq)

def box12112_30_gram142 : Tree 12 := .close 63 0xa253a243a3724352a3425342a251432154ba51baa1b7b176b1a4a1946194a964b5634263b1635163a653b372a3724372a17276326532b432b132713264814271a341a721432174ba4398a3b7b376b27693656194768364837283b26342638163a25365825382b372a1728632b432813271326132a341a721432184902130
private theorem box12112_30_gram142_checked : box12112_30_gram142.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram141_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram142_run (by decide +kernel)

private def box12112_30_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram141_right.bind (run row12112Orientation.signs 7 0x3296928693848632927143212130))).map Grid.toRows)
private def box12112_30_gram143_run0 : Option (Grid 12) := box12112_30_gram143_run0Rows.map Grid.ofRows
private theorem box12112_30_gram143_run0_eq : (box12112_30_gram141_right.bind (run row12112Orientation.signs 7 0x3296928693848632927143212130)) = box12112_30_gram143_run0 := by decide +kernel

private theorem box12112_30_gram143_run : box12112_30_gram141_right.bind (run row12112Orientation.signs 7 0x3296928693848632927143212130) = box12112_30_gram143_run0 :=
  box12112_30_gram143_run0_eq

def box12112_30_gram143 : Tree 12 := .close 7 0x3296928693848632927143212130
private theorem box12112_30_gram143_checked : box12112_30_gram143.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram141_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram143_run (by decide +kernel)

def box12112_30_gram141 : Tree 12 := .split 74 0x4263643240819071423143214398a3b79176a194a9849783426343214263816343218490439861974296936590659783b2639582b3726481408192718490713270324081907140314398619791767285936590659783b263816395827582713270328491439192719071619791767285936581639582753265327132927161979286b3769176a285768372835382508286328032 2 3 (32865149127914) box12112_30_gram142 box12112_30_gram143
private theorem box12112_30_gram141_checked : box12112_30_gram141.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram140_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram141_run box12112_30_gram141_left_eq box12112_30_gram141_right_eq box12112_30_gram142_checked box12112_30_gram143_checked

private def box12112_30_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram140_right.bind (run row12112Orientation.signs 32 0x51baa1b7b1a4a194b481a941a7218490a150a0b8a0b7a8b5b1a5b5635163b063b872b372b17284914081a05190314031a72143989365a194b863b2639582b3729172506265328132713251327032849192719286b27691767683728381635382508286328032))).map Grid.toRows)
private def box12112_30_gram144_run0 : Option (Grid 12) := box12112_30_gram144_run0Rows.map Grid.ofRows
private theorem box12112_30_gram144_run0_eq : (box12112_30_gram140_right.bind (run row12112Orientation.signs 32 0x51baa1b7b1a4a194b481a941a7218490a150a0b8a0b7a8b5b1a5b5635163b063b872b372b17284914081a05190314031a72143989365a194b863b2639582b3729172506265328132713251327032849192719286b27691767683728381635382508286328032)) = box12112_30_gram144_run0 := by decide +kernel

private def box12112_30_gram144_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram144_run0.bind (run row12112Orientation.signs 19 0x51baa1b7b1a4a194b481a941a7218490a150a0b8a0b7a8b5b1a5b5635163b063b872b372b172))).map Grid.toRows)
private def box12112_30_gram144_run32 : Option (Grid 12) := box12112_30_gram144_run32Rows.map Grid.ofRows
private theorem box12112_30_gram144_run32_eq : (box12112_30_gram144_run0.bind (run row12112Orientation.signs 19 0x51baa1b7b1a4a194b481a941a7218490a150a0b8a0b7a8b5b1a5b5635163b063b872b372b172)) = box12112_30_gram144_run32 := by decide +kernel

private theorem box12112_30_gram144_run : box12112_30_gram140_right.bind (run row12112Orientation.signs 51 0x51baa1b7b1a4a194b481a941a7218490a150a0b8a0b7a8b5b1a5b5635163b063b872b372b17284914081a05190314031a72143989365a194b863b2639582b3729172506265328132713251327032849192719286b27691767683728381635382508286328032) = box12112_30_gram144_run32 :=
  run_from_eq row12112Orientation.signs 32 19 0x51baa1b7b1a4a194b481a941a7218490a150a0b8a0b7a8b5b1a5b5635163b063b872b372b17284914081a05190314031a72143989365a194b863b2639582b3729172506265328132713251327032849192719286b27691767683728381635382508286328032 box12112_30_gram144_run0_eq (box12112_30_gram144_run32_eq)

def box12112_30_gram144 : Tree 12 := .close 51 0x51baa1b7b1a4a194b481a941a7218490a150a0b8a0b7a8b5b1a5b5635163b063b872b372b17284914081a05190314031a72143989365a194b863b2639582b3729172506265328132713251327032849192719286b27691767683728381635382508286328032
private theorem box12112_30_gram144_checked : box12112_30_gram144.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram140_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram144_run (by decide +kernel)

def box12112_30_gram140 : Tree 12 := .split 3 0x506261326032 2 8 (-154613571705922) box12112_30_gram141 box12112_30_gram144
private theorem box12112_30_gram140_checked : box12112_30_gram140.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram139_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram140_run box12112_30_gram140_left_eq box12112_30_gram140_right_eq box12112_30_gram141_checked box12112_30_gram144_checked

private def box12112_30_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram139_right.bind (run row12112Orientation.signs 3 0x865265326132))).map Grid.toRows)
private def box12112_30_gram145_run0 : Option (Grid 12) := box12112_30_gram145_run0Rows.map Grid.ofRows
private theorem box12112_30_gram145_run0_eq : (box12112_30_gram139_right.bind (run row12112Orientation.signs 3 0x865265326132)) = box12112_30_gram145_run0 := by decide +kernel

private theorem box12112_30_gram145_run : box12112_30_gram139_right.bind (run row12112Orientation.signs 3 0x865265326132) = box12112_30_gram145_run0 :=
  box12112_30_gram145_run0_eq

private def box12112_30_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram145_run0 0 0 2 8 (-154613571705922) false).map Grid.toRows)
private def box12112_30_gram145_left : Option (Grid 12) := box12112_30_gram145_leftRows.map Grid.ofRows
private theorem box12112_30_gram145_left_eq : splitChild? row12112Orientation.signs box12112_30_gram145_run0 0 0 2 8 (-154613571705922) false = box12112_30_gram145_left := by decide +kernel

private def box12112_30_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram145_run0 0 0 2 8 (-154613571705922) true).map Grid.toRows)
private def box12112_30_gram145_right : Option (Grid 12) := box12112_30_gram145_rightRows.map Grid.ofRows
private theorem box12112_30_gram145_right_eq : splitChild? row12112Orientation.signs box12112_30_gram145_run0 0 0 2 8 (-154613571705922) true = box12112_30_gram145_right := by decide +kernel

private def box12112_30_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram145_left.bind (run row12112Orientation.signs 18 0x91727285978381637582713272859365a194958291727532653292719286728353828632))).map Grid.toRows)
private def box12112_30_gram146_run0 : Option (Grid 12) := box12112_30_gram146_run0Rows.map Grid.ofRows
private theorem box12112_30_gram146_run0_eq : (box12112_30_gram145_left.bind (run row12112Orientation.signs 18 0x91727285978381637582713272859365a194958291727532653292719286728353828632)) = box12112_30_gram146_run0 := by decide +kernel

private theorem box12112_30_gram146_run : box12112_30_gram145_left.bind (run row12112Orientation.signs 18 0x91727285978381637582713272859365a194958291727532653292719286728353828632) = box12112_30_gram146_run0 :=
  box12112_30_gram146_run0_eq

private def box12112_30_gram146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram146_run0 0 0 2 3 (32865149127914) false).map Grid.toRows)
private def box12112_30_gram146_left : Option (Grid 12) := box12112_30_gram146_leftRows.map Grid.ofRows
private theorem box12112_30_gram146_left_eq : splitChild? row12112Orientation.signs box12112_30_gram146_run0 0 0 2 3 (32865149127914) false = box12112_30_gram146_left := by decide +kernel

private def box12112_30_gram146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram146_run0 0 0 2 3 (32865149127914) true).map Grid.toRows)
private def box12112_30_gram146_right : Option (Grid 12) := box12112_30_gram146_rightRows.map Grid.ofRows
private theorem box12112_30_gram146_right_eq : splitChild? row12112Orientation.signs box12112_30_gram146_run0 0 0 2 3 (32865149127914) true = box12112_30_gram146_right := by decide +kernel

private def box12112_30_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram146_left.bind (run row12112Orientation.signs 32 0x51baa1b7b194b983b563b463b972b372b172a172b432648192714361a7218490431042104398a28593659065b2638132713284914081907140519086b376768372838163516353829172506286327632653281327132613280327032603284912130))).map Grid.toRows)
private def box12112_30_gram147_run0 : Option (Grid 12) := box12112_30_gram147_run0Rows.map Grid.ofRows
private theorem box12112_30_gram147_run0_eq : (box12112_30_gram146_left.bind (run row12112Orientation.signs 32 0x51baa1b7b194b983b563b463b972b372b172a172b432648192714361a7218490431042104398a28593659065b2638132713284914081907140519086b376768372838163516353829172506286327632653281327132613280327032603284912130)) = box12112_30_gram147_run0 := by decide +kernel

private def box12112_30_gram147_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram147_run0.bind (run row12112Orientation.signs 17 0x51baa1b7b194b983b563b463b972b372b172a172b432648192714361a72184904310))).map Grid.toRows)
private def box12112_30_gram147_run32 : Option (Grid 12) := box12112_30_gram147_run32Rows.map Grid.ofRows
private theorem box12112_30_gram147_run32_eq : (box12112_30_gram147_run0.bind (run row12112Orientation.signs 17 0x51baa1b7b194b983b563b463b972b372b172a172b432648192714361a72184904310)) = box12112_30_gram147_run32 := by decide +kernel

private theorem box12112_30_gram147_run : box12112_30_gram146_left.bind (run row12112Orientation.signs 49 0x51baa1b7b194b983b563b463b972b372b172a172b432648192714361a7218490431042104398a28593659065b2638132713284914081907140519086b376768372838163516353829172506286327632653281327132613280327032603284912130) = box12112_30_gram147_run32 :=
  run_from_eq row12112Orientation.signs 32 17 0x51baa1b7b194b983b563b463b972b372b172a172b432648192714361a7218490431042104398a28593659065b2638132713284914081907140519086b376768372838163516353829172506286327632653281327132613280327032603284912130 box12112_30_gram147_run0_eq (box12112_30_gram147_run32_eq)

def box12112_30_gram147 : Tree 12 := .close 49 0x51baa1b7b194b983b563b463b972b372b172a172b432648192714361a7218490431042104398a28593659065b2638132713284914081907140519086b376768372838163516353829172506286327632653281327132613280327032603284912130
private theorem box12112_30_gram147_checked : box12112_30_gram147.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram146_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram147_run (by decide +kernel)

private def box12112_30_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram146_right.bind (run row12112Orientation.signs 24 0x946164314321648042104398619891839362849143918196928691728652863265328132713261328032603292712130))).map Grid.toRows)
private def box12112_30_gram148_run0 : Option (Grid 12) := box12112_30_gram148_run0Rows.map Grid.ofRows
private theorem box12112_30_gram148_run0_eq : (box12112_30_gram146_right.bind (run row12112Orientation.signs 24 0x946164314321648042104398619891839362849143918196928691728652863265328132713261328032603292712130)) = box12112_30_gram148_run0 := by decide +kernel

private theorem box12112_30_gram148_run : box12112_30_gram146_right.bind (run row12112Orientation.signs 24 0x946164314321648042104398619891839362849143918196928691728652863265328132713261328032603292712130) = box12112_30_gram148_run0 :=
  box12112_30_gram148_run0_eq

def box12112_30_gram148 : Tree 12 := .close 24 0x946164314321648042104398619891839362849143918196928691728652863265328132713261328032603292712130
private theorem box12112_30_gram148_checked : box12112_30_gram148.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram146_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram148_run (by decide +kernel)

def box12112_30_gram146 : Tree 12 := .split 18 0x91727285978381637582713272859365a194958291727532653292719286728353828632 2 3 (32865149127914) box12112_30_gram147 box12112_30_gram148
private theorem box12112_30_gram146_checked : box12112_30_gram146.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram145_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram146_run box12112_30_gram146_left_eq box12112_30_gram146_right_eq box12112_30_gram147_checked box12112_30_gram148_checked

private def box12112_30_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram145_right.bind (run row12112Orientation.signs 23 0x51baa1b8a8b5b1a5b563b163b872b372b172a194b863b263b37291729286b2767683728381635163658253828632))).map Grid.toRows)
private def box12112_30_gram149_run0 : Option (Grid 12) := box12112_30_gram149_run0Rows.map Grid.ofRows
private theorem box12112_30_gram149_run0_eq : (box12112_30_gram145_right.bind (run row12112Orientation.signs 23 0x51baa1b8a8b5b1a5b563b163b872b372b172a194b863b263b37291729286b2767683728381635163658253828632)) = box12112_30_gram149_run0 := by decide +kernel

private theorem box12112_30_gram149_run : box12112_30_gram145_right.bind (run row12112Orientation.signs 23 0x51baa1b8a8b5b1a5b563b163b872b372b172a194b863b263b37291729286b2767683728381635163658253828632) = box12112_30_gram149_run0 :=
  box12112_30_gram149_run0_eq

def box12112_30_gram149 : Tree 12 := .close 23 0x51baa1b8a8b5b1a5b563b163b872b372b172a194b863b263b37291729286b2767683728381635163658253828632
private theorem box12112_30_gram149_checked : box12112_30_gram149.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram145_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram149_run (by decide +kernel)

def box12112_30_gram145 : Tree 12 := .split 3 0x865265326132 2 8 (-154613571705922) box12112_30_gram146 box12112_30_gram149
private theorem box12112_30_gram145_checked : box12112_30_gram145.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram139_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram145_run box12112_30_gram145_left_eq box12112_30_gram145_right_eq box12112_30_gram146_checked box12112_30_gram149_checked

def box12112_30_gram139 : Tree 12 := .split 7 0x9172928686528632653271322130 3 6 (-30983639790632) box12112_30_gram140 box12112_30_gram145
private theorem box12112_30_gram139_checked : box12112_30_gram139.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram138_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram139_run box12112_30_gram139_left_eq box12112_30_gram139_right_eq box12112_30_gram140_checked box12112_30_gram145_checked

private def box12112_30_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram138_right.bind (run row12112Orientation.signs 25 0x6194649164818621619781969183936276328491927161978196928691767683728391728152863281327132613251322130))).map Grid.toRows)
private def box12112_30_gram150_run0 : Option (Grid 12) := box12112_30_gram150_run0Rows.map Grid.ofRows
private theorem box12112_30_gram150_run0_eq : (box12112_30_gram138_right.bind (run row12112Orientation.signs 25 0x6194649164818621619781969183936276328491927161978196928691767683728391728152863281327132613251322130)) = box12112_30_gram150_run0 := by decide +kernel

private theorem box12112_30_gram150_run : box12112_30_gram138_right.bind (run row12112Orientation.signs 25 0x6194649164818621619781969183936276328491927161978196928691767683728391728152863281327132613251322130) = box12112_30_gram150_run0 :=
  box12112_30_gram150_run0_eq

def box12112_30_gram150 : Tree 12 := .close 25 0x6194649164818621619781969183936276328491927161978196928691767683728391728152863281327132613251322130
private theorem box12112_30_gram150_checked : box12112_30_gram150.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram138_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram150_run (by decide +kernel)

def box12112_30_gram138 : Tree 12 := .split 2 0xa2857283 2 3 (35853926302227) box12112_30_gram139 box12112_30_gram150
private theorem box12112_30_gram138_checked : box12112_30_gram138.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram137_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram138_run box12112_30_gram138_left_eq box12112_30_gram138_right_eq box12112_30_gram139_checked box12112_30_gram150_checked

private def box12112_30_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram137_right.bind (run row12112Orientation.signs 3 0x816386328652))).map Grid.toRows)
private def box12112_30_gram151_run0 : Option (Grid 12) := box12112_30_gram151_run0Rows.map Grid.ofRows
private theorem box12112_30_gram151_run0_eq : (box12112_30_gram137_right.bind (run row12112Orientation.signs 3 0x816386328652)) = box12112_30_gram151_run0 := by decide +kernel

private theorem box12112_30_gram151_run : box12112_30_gram137_right.bind (run row12112Orientation.signs 3 0x816386328652) = box12112_30_gram151_run0 :=
  box12112_30_gram151_run0_eq

private def box12112_30_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram151_run0 0 0 2 3 (35853926302227) false).map Grid.toRows)
private def box12112_30_gram151_left : Option (Grid 12) := box12112_30_gram151_leftRows.map Grid.ofRows
private theorem box12112_30_gram151_left_eq : splitChild? row12112Orientation.signs box12112_30_gram151_run0 0 0 2 3 (35853926302227) false = box12112_30_gram151_left := by decide +kernel

private def box12112_30_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram151_run0 0 0 2 3 (35853926302227) true).map Grid.toRows)
private def box12112_30_gram151_right : Option (Grid 12) := box12112_30_gram151_rightRows.map Grid.ofRows
private theorem box12112_30_gram151_right_eq : splitChild? row12112Orientation.signs box12112_30_gram151_run0 0 0 2 3 (35853926302227) true = box12112_30_gram151_right := by decide +kernel

private def box12112_30_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram151_left.bind (run row12112Orientation.signs 32 0x51baa1b8b1a5b832b132a150a0b8a8b5b063b372b832b532a051a194b263b3729172b263b372b2635163b3725062a0526532713251329286b27676837283538250628632813261328032603250322130))).map Grid.toRows)
private def box12112_30_gram152_run0 : Option (Grid 12) := box12112_30_gram152_run0Rows.map Grid.ofRows
private theorem box12112_30_gram152_run0_eq : (box12112_30_gram151_left.bind (run row12112Orientation.signs 32 0x51baa1b8b1a5b832b132a150a0b8a8b5b063b372b832b532a051a194b263b3729172b263b372b2635163b3725062a0526532713251329286b27676837283538250628632813261328032603250322130)) = box12112_30_gram152_run0 := by decide +kernel

private def box12112_30_gram152_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram152_run0.bind (run row12112Orientation.signs 8 0x51baa1b8b1a5b832b132a150a0b8a8b5))).map Grid.toRows)
private def box12112_30_gram152_run32 : Option (Grid 12) := box12112_30_gram152_run32Rows.map Grid.ofRows
private theorem box12112_30_gram152_run32_eq : (box12112_30_gram152_run0.bind (run row12112Orientation.signs 8 0x51baa1b8b1a5b832b132a150a0b8a8b5)) = box12112_30_gram152_run32 := by decide +kernel

private theorem box12112_30_gram152_run : box12112_30_gram151_left.bind (run row12112Orientation.signs 40 0x51baa1b8b1a5b832b132a150a0b8a8b5b063b372b832b532a051a194b263b3729172b263b372b2635163b3725062a0526532713251329286b27676837283538250628632813261328032603250322130) = box12112_30_gram152_run32 :=
  run_from_eq row12112Orientation.signs 32 8 0x51baa1b8b1a5b832b132a150a0b8a8b5b063b372b832b532a051a194b263b3729172b263b372b2635163b3725062a0526532713251329286b27676837283538250628632813261328032603250322130 box12112_30_gram152_run0_eq (box12112_30_gram152_run32_eq)

def box12112_30_gram152 : Tree 12 := .close 40 0x51baa1b8b1a5b832b132a150a0b8a8b5b063b372b832b532a051a194b263b3729172b263b372b2635163b3725062a0526532713251329286b27676837283538250628632813261328032603250322130
private theorem box12112_30_gram152_checked : box12112_30_gram152.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram151_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram152_run (by decide +kernel)

private def box12112_30_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram151_right.bind (run row12112Orientation.signs 32 0xb432428184614321849042966483b263b37240819271907143616480b263b372849143918073b263b372917293629062713270329286b2767683728386328132613260322130))).map Grid.toRows)
private def box12112_30_gram153_run0 : Option (Grid 12) := box12112_30_gram153_run0Rows.map Grid.ofRows
private theorem box12112_30_gram153_run0_eq : (box12112_30_gram151_right.bind (run row12112Orientation.signs 32 0xb432428184614321849042966483b263b37240819271907143616480b263b372849143918073b263b372917293629062713270329286b2767683728386328132613260322130)) = box12112_30_gram153_run0 := by decide +kernel

private def box12112_30_gram153_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram153_run0.bind (run row12112Orientation.signs 3 0xb43242818461))).map Grid.toRows)
private def box12112_30_gram153_run32 : Option (Grid 12) := box12112_30_gram153_run32Rows.map Grid.ofRows
private theorem box12112_30_gram153_run32_eq : (box12112_30_gram153_run0.bind (run row12112Orientation.signs 3 0xb43242818461)) = box12112_30_gram153_run32 := by decide +kernel

private theorem box12112_30_gram153_run : box12112_30_gram151_right.bind (run row12112Orientation.signs 35 0xb432428184614321849042966483b263b37240819271907143616480b263b372849143918073b263b372917293629062713270329286b2767683728386328132613260322130) = box12112_30_gram153_run32 :=
  run_from_eq row12112Orientation.signs 32 3 0xb432428184614321849042966483b263b37240819271907143616480b263b372849143918073b263b372917293629062713270329286b2767683728386328132613260322130 box12112_30_gram153_run0_eq (box12112_30_gram153_run32_eq)

def box12112_30_gram153 : Tree 12 := .close 35 0xb432428184614321849042966483b263b37240819271907143616480b263b372849143918073b263b372917293629062713270329286b2767683728386328132613260322130
private theorem box12112_30_gram153_checked : box12112_30_gram153.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram151_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram153_run (by decide +kernel)

def box12112_30_gram151 : Tree 12 := .split 3 0x816386328652 2 3 (35853926302227) box12112_30_gram152 box12112_30_gram153
private theorem box12112_30_gram151_checked : box12112_30_gram151.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram137_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram151_run box12112_30_gram151_left_eq box12112_30_gram151_right_eq box12112_30_gram152_checked box12112_30_gram153_checked

def box12112_30_gram137 : Tree 12 := .split 3 0xb16565326132 2 8 (-149625240865760) box12112_30_gram138 box12112_30_gram151
theorem box12112_30_gram137_checked : box12112_30_gram137.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram123_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram137_run box12112_30_gram137_left_eq box12112_30_gram137_right_eq box12112_30_gram138_checked box12112_30_gram151_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
