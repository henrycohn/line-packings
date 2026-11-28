module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box29.Bounds

/-! # Gram checks for row 27686 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_29_gram2351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2350_left.bind (run row27686Orientation.signs 5 0x9140403143a754a1a471))).map Grid.toRows)
private def box27686_29_gram2351_run0 : Option (Grid 12) := box27686_29_gram2351_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2351_run0_eq : (box27686_29_gram2350_left.bind (run row27686Orientation.signs 5 0x9140403143a754a1a471)) = box27686_29_gram2351_run0 := by decide +kernel

private theorem box27686_29_gram2351_run : box27686_29_gram2350_left.bind (run row27686Orientation.signs 5 0x9140403143a754a1a471) = box27686_29_gram2351_run0 :=
  box27686_29_gram2351_run0_eq

private def box27686_29_gram2351_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2351_run0 0 0 1 7 (-40357871039510) false).map Grid.toRows)
private def box27686_29_gram2351_left : Option (Grid 12) := box27686_29_gram2351_leftRows.map Grid.ofRows
private theorem box27686_29_gram2351_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2351_run0 0 0 1 7 (-40357871039510) false = box27686_29_gram2351_left := by decide +kernel

private def box27686_29_gram2351_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2351_run0 0 0 1 7 (-40357871039510) true).map Grid.toRows)
private def box27686_29_gram2351_right : Option (Grid 12) := box27686_29_gram2351_rightRows.map Grid.ofRows
private theorem box27686_29_gram2351_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2351_run0 0 0 1 7 (-40357871039510) true = box27686_29_gram2351_right := by decide +kernel

private def box27686_29_gram2352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2351_left.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
private def box27686_29_gram2352_run0 : Option (Grid 12) := box27686_29_gram2352_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2352_run0_eq : (box27686_29_gram2351_left.bind (run row27686Orientation.signs 1 0xa471)) = box27686_29_gram2352_run0 := by decide +kernel

private theorem box27686_29_gram2352_run : box27686_29_gram2351_left.bind (run row27686Orientation.signs 1 0xa471) = box27686_29_gram2352_run0 :=
  box27686_29_gram2352_run0_eq

private def box27686_29_gram2352_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2352_run0 0 0 3 7 (27254938469181) false).map Grid.toRows)
private def box27686_29_gram2352_left : Option (Grid 12) := box27686_29_gram2352_leftRows.map Grid.ofRows
private theorem box27686_29_gram2352_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2352_run0 0 0 3 7 (27254938469181) false = box27686_29_gram2352_left := by decide +kernel

private def box27686_29_gram2352_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2352_run0 0 0 3 7 (27254938469181) true).map Grid.toRows)
private def box27686_29_gram2352_right : Option (Grid 12) := box27686_29_gram2352_rightRows.map Grid.ofRows
private theorem box27686_29_gram2352_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2352_run0 0 0 3 7 (27254938469181) true = box27686_29_gram2352_right := by decide +kernel

private def box27686_29_gram2353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2352_left.bind (run row27686Orientation.signs 32 0x7632a94021303210a273827381732173a0736352703287a12130321061a5527321734031a6212130321043a7a97487a375a3a27321739143a371537143717031))).map Grid.toRows)
private def box27686_29_gram2353_run0 : Option (Grid 12) := box27686_29_gram2353_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2353_run0_eq : (box27686_29_gram2352_left.bind (run row27686Orientation.signs 32 0x7632a94021303210a273827381732173a0736352703287a12130321061a5527321734031a6212130321043a7a97487a375a3a27321739143a371537143717031)) = box27686_29_gram2353_run0 := by decide +kernel

private theorem box27686_29_gram2353_run : box27686_29_gram2352_left.bind (run row27686Orientation.signs 32 0x7632a94021303210a273827381732173a0736352703287a12130321061a5527321734031a6212130321043a7a97487a375a3a27321739143a371537143717031) = box27686_29_gram2353_run0 :=
  box27686_29_gram2353_run0_eq

private def box27686_29_gram2353_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2353_run0 0 0 1 10 (124953344986881) false).map Grid.toRows)
private def box27686_29_gram2353_left : Option (Grid 12) := box27686_29_gram2353_leftRows.map Grid.ofRows
private theorem box27686_29_gram2353_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2353_run0 0 0 1 10 (124953344986881) false = box27686_29_gram2353_left := by decide +kernel

private def box27686_29_gram2353_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2353_run0 0 0 1 10 (124953344986881) true).map Grid.toRows)
private def box27686_29_gram2353_right : Option (Grid 12) := box27686_29_gram2353_rightRows.map Grid.ofRows
private theorem box27686_29_gram2353_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2353_run0 0 0 1 10 (124953344986881) true = box27686_29_gram2353_right := by decide +kernel

private def box27686_29_gram2354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2353_left.bind (run row27686Orientation.signs 30 0x81628132826186b996b898b661a5817396719731a621862176219840914084a761a587a382a390a380a3a2738173a073807387a182a1a471a371a621))).map Grid.toRows)
private def box27686_29_gram2354_run0 : Option (Grid 12) := box27686_29_gram2354_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2354_run0_eq : (box27686_29_gram2353_left.bind (run row27686Orientation.signs 30 0x81628132826186b996b898b661a5817396719731a621862176219840914084a761a587a382a390a380a3a2738173a073807387a182a1a471a371a621)) = box27686_29_gram2354_run0 := by decide +kernel

private theorem box27686_29_gram2354_run : box27686_29_gram2353_left.bind (run row27686Orientation.signs 30 0x81628132826186b996b898b661a5817396719731a621862176219840914084a761a587a382a390a380a3a2738173a073807387a182a1a471a371a621) = box27686_29_gram2354_run0 :=
  box27686_29_gram2354_run0_eq

def box27686_29_gram2354 : Tree 12 := .close 30 0x81628132826186b996b898b661a5817396719731a621862176219840914084a761a587a382a390a380a3a2738173a073807387a182a1a471a371a621
private theorem box27686_29_gram2354_checked : box27686_29_gram2354.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2353_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2354_run (by decide +kernel)

private def box27686_29_gram2355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2353_right.bind (run row27686Orientation.signs 32 0x98b661a59671a6218621762161a5a62161a5a62161a57632635287a163719731a621a940914061a590a385735273817387a15371a621a94061a575a390a382738173914353714031a621a94043a761a5957487a375a3a273a07387a175a154a182a1a471a371a621))).map Grid.toRows)
private def box27686_29_gram2355_run0 : Option (Grid 12) := box27686_29_gram2355_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2355_run0_eq : (box27686_29_gram2353_right.bind (run row27686Orientation.signs 32 0x98b661a59671a6218621762161a5a62161a5a62161a57632635287a163719731a621a940914061a590a385735273817387a15371a621a94061a575a390a382738173914353714031a621a94043a761a5957487a375a3a273a07387a175a154a182a1a471a371a621)) = box27686_29_gram2355_run0 := by decide +kernel

private def box27686_29_gram2355_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2355_run0.bind (run row27686Orientation.signs 20 0x98b661a59671a6218621762161a5a62161a5a62161a57632635287a163719731a621a940914061a5))).map Grid.toRows)
private def box27686_29_gram2355_run32 : Option (Grid 12) := box27686_29_gram2355_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2355_run32_eq : (box27686_29_gram2355_run0.bind (run row27686Orientation.signs 20 0x98b661a59671a6218621762161a5a62161a5a62161a57632635287a163719731a621a940914061a5)) = box27686_29_gram2355_run32 := by decide +kernel

private theorem box27686_29_gram2355_run : box27686_29_gram2353_right.bind (run row27686Orientation.signs 52 0x98b661a59671a6218621762161a5a62161a5a62161a57632635287a163719731a621a940914061a590a385735273817387a15371a621a94061a575a390a382738173914353714031a621a94043a761a5957487a375a3a273a07387a175a154a182a1a471a371a621) = box27686_29_gram2355_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x98b661a59671a6218621762161a5a62161a5a62161a57632635287a163719731a621a940914061a590a385735273817387a15371a621a94061a575a390a382738173914353714031a621a94043a761a5957487a375a3a273a07387a175a154a182a1a471a371a621 box27686_29_gram2355_run0_eq (box27686_29_gram2355_run32_eq)

private def box27686_29_gram2355_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2355_run32 0 0 1 7 (-45873244227345) false).map Grid.toRows)
private def box27686_29_gram2355_left : Option (Grid 12) := box27686_29_gram2355_leftRows.map Grid.ofRows
private theorem box27686_29_gram2355_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2355_run32 0 0 1 7 (-45873244227345) false = box27686_29_gram2355_left := by decide +kernel

private def box27686_29_gram2355_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2355_run32 0 0 1 7 (-45873244227345) true).map Grid.toRows)
private def box27686_29_gram2355_right : Option (Grid 12) := box27686_29_gram2355_rightRows.map Grid.ofRows
private theorem box27686_29_gram2355_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2355_run32 0 0 1 7 (-45873244227345) true = box27686_29_gram2355_right := by decide +kernel

private def box27686_29_gram2356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2355_left.bind (run row27686Orientation.signs 32 0xa3b6b3a6ba96ba86a68585a3a693a98396839873ba92a38263528571537182619731862192a0a9409840321086b996b884a798b661a587a382a390a3a983a273527381732173a073807398539543914375a196719571a4715471a3715371437197317031a62186217621))).map Grid.toRows)
private def box27686_29_gram2356_run0 : Option (Grid 12) := box27686_29_gram2356_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2356_run0_eq : (box27686_29_gram2355_left.bind (run row27686Orientation.signs 32 0xa3b6b3a6ba96ba86a68585a3a693a98396839873ba92a38263528571537182619731862192a0a9409840321086b996b884a798b661a587a382a390a3a983a273527381732173a073807398539543914375a196719571a4715471a3715371437197317031a62186217621)) = box27686_29_gram2356_run0 := by decide +kernel

private def box27686_29_gram2356_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2356_run0.bind (run row27686Orientation.signs 21 0xa3b6b3a6ba96ba86a68585a3a693a98396839873ba92a38263528571537182619731862192a0a9409840))).map Grid.toRows)
private def box27686_29_gram2356_run32 : Option (Grid 12) := box27686_29_gram2356_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2356_run32_eq : (box27686_29_gram2356_run0.bind (run row27686Orientation.signs 21 0xa3b6b3a6ba96ba86a68585a3a693a98396839873ba92a38263528571537182619731862192a0a9409840)) = box27686_29_gram2356_run32 := by decide +kernel

private theorem box27686_29_gram2356_run : box27686_29_gram2355_left.bind (run row27686Orientation.signs 53 0xa3b6b3a6ba96ba86a68585a3a693a98396839873ba92a38263528571537182619731862192a0a9409840321086b996b884a798b661a587a382a390a3a983a273527381732173a073807398539543914375a196719571a4715471a3715371437197317031a62186217621) = box27686_29_gram2356_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0xa3b6b3a6ba96ba86a68585a3a693a98396839873ba92a38263528571537182619731862192a0a9409840321086b996b884a798b661a587a382a390a3a983a273527381732173a073807398539543914375a196719571a4715471a3715371437197317031a62186217621 box27686_29_gram2356_run0_eq (box27686_29_gram2356_run32_eq)

def box27686_29_gram2356 : Tree 12 := .close 53 0xa3b6b3a6ba96ba86a68585a3a693a98396839873ba92a38263528571537182619731862192a0a9409840321086b996b884a798b661a587a382a390a3a983a273527381732173a073807398539543914375a196719571a4715471a3715371437197317031a62186217621
private theorem box27686_29_gram2356_checked : box27686_29_gram2356.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2355_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2356_run (by decide +kernel)

private def box27686_29_gram2357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2355_right.bind (run row27686Orientation.signs 32 0x409898b6807396718471973140318621762198402130321086b996b884a798b6617587a382a390a381732173807398539543914387a175a154a196719571a471a3715371437197317621))).map Grid.toRows)
private def box27686_29_gram2357_run0 : Option (Grid 12) := box27686_29_gram2357_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2357_run0_eq : (box27686_29_gram2355_right.bind (run row27686Orientation.signs 32 0x409898b6807396718471973140318621762198402130321086b996b884a798b6617587a382a390a381732173807398539543914387a175a154a196719571a471a3715371437197317621)) = box27686_29_gram2357_run0 := by decide +kernel

private def box27686_29_gram2357_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2357_run0.bind (run row27686Orientation.signs 5 0x409898b6807396718471))).map Grid.toRows)
private def box27686_29_gram2357_run32 : Option (Grid 12) := box27686_29_gram2357_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2357_run32_eq : (box27686_29_gram2357_run0.bind (run row27686Orientation.signs 5 0x409898b6807396718471)) = box27686_29_gram2357_run32 := by decide +kernel

private theorem box27686_29_gram2357_run : box27686_29_gram2355_right.bind (run row27686Orientation.signs 37 0x409898b6807396718471973140318621762198402130321086b996b884a798b6617587a382a390a381732173807398539543914387a175a154a196719571a471a3715371437197317621) = box27686_29_gram2357_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x409898b6807396718471973140318621762198402130321086b996b884a798b6617587a382a390a381732173807398539543914387a175a154a196719571a471a3715371437197317621 box27686_29_gram2357_run0_eq (box27686_29_gram2357_run32_eq)

def box27686_29_gram2357 : Tree 12 := .close 37 0x409898b6807396718471973140318621762198402130321086b996b884a798b6617587a382a390a381732173807398539543914387a175a154a196719571a471a3715371437197317621
private theorem box27686_29_gram2357_checked : box27686_29_gram2357.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2355_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2357_run (by decide +kernel)

def box27686_29_gram2355 : Tree 12 := .split 52 0x98b661a59671a6218621762161a5a62161a5a62161a57632635287a163719731a621a940914061a590a385735273817387a15371a621a94061a575a390a382738173914353714031a621a94043a761a5957487a375a3a273a07387a175a154a182a1a471a371a621 1 7 (-45873244227345) box27686_29_gram2356 box27686_29_gram2357
private theorem box27686_29_gram2355_checked : box27686_29_gram2355.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2353_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2355_run box27686_29_gram2355_left_eq box27686_29_gram2355_right_eq box27686_29_gram2356_checked box27686_29_gram2357_checked

def box27686_29_gram2353 : Tree 12 := .split 32 0x7632a94021303210a273827381732173a0736352703287a12130321061a5527321734031a6212130321043a7a97487a375a3a27321739143a371537143717031 1 10 (124953344986881) box27686_29_gram2354 box27686_29_gram2355
private theorem box27686_29_gram2353_checked : box27686_29_gram2353.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2352_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2353_run box27686_29_gram2353_left_eq box27686_29_gram2353_right_eq box27686_29_gram2354_checked box27686_29_gram2355_checked

private def box27686_29_gram2358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2352_right.bind (run row27686Orientation.signs 32 0x76212130321061a5a27382738173217387a1a6212130321061a58173217387a19731a9402130321081732173914390434031a6212130321043a7a97487a3a2732173a073a37143717031))).map Grid.toRows)
private def box27686_29_gram2358_run0 : Option (Grid 12) := box27686_29_gram2358_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2358_run0_eq : (box27686_29_gram2352_right.bind (run row27686Orientation.signs 32 0x76212130321061a5a27382738173217387a1a6212130321061a58173217387a19731a9402130321081732173914390434031a6212130321043a7a97487a3a2732173a073a37143717031)) = box27686_29_gram2358_run0 := by decide +kernel

private def box27686_29_gram2358_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2358_run0.bind (run row27686Orientation.signs 5 0x76212130321061a5a273))).map Grid.toRows)
private def box27686_29_gram2358_run32 : Option (Grid 12) := box27686_29_gram2358_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2358_run32_eq : (box27686_29_gram2358_run0.bind (run row27686Orientation.signs 5 0x76212130321061a5a273)) = box27686_29_gram2358_run32 := by decide +kernel

private theorem box27686_29_gram2358_run : box27686_29_gram2352_right.bind (run row27686Orientation.signs 37 0x76212130321061a5a27382738173217387a1a6212130321061a58173217387a19731a9402130321081732173914390434031a6212130321043a7a97487a3a2732173a073a37143717031) = box27686_29_gram2358_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x76212130321061a5a27382738173217387a1a6212130321061a58173217387a19731a9402130321081732173914390434031a6212130321043a7a97487a3a2732173a073a37143717031 box27686_29_gram2358_run0_eq (box27686_29_gram2358_run32_eq)

private def box27686_29_gram2358_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2358_run32 0 0 1 10 (124953344986881) false).map Grid.toRows)
private def box27686_29_gram2358_left : Option (Grid 12) := box27686_29_gram2358_leftRows.map Grid.ofRows
private theorem box27686_29_gram2358_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2358_run32 0 0 1 10 (124953344986881) false = box27686_29_gram2358_left := by decide +kernel

private def box27686_29_gram2358_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2358_run32 0 0 1 10 (124953344986881) true).map Grid.toRows)
private def box27686_29_gram2358_right : Option (Grid 12) := box27686_29_gram2358_rightRows.map Grid.ofRows
private theorem box27686_29_gram2358_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2358_run32 0 0 1 10 (124953344986881) true = box27686_29_gram2358_right := by decide +kernel

private def box27686_29_gram2359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2358_left.bind (run row27686Orientation.signs 19 0x81628132826186b996b898b696718621984084a761a587a382a380a3a0738073a471a371a621))).map Grid.toRows)
private def box27686_29_gram2359_run0 : Option (Grid 12) := box27686_29_gram2359_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2359_run0_eq : (box27686_29_gram2358_left.bind (run row27686Orientation.signs 19 0x81628132826186b996b898b696718621984084a761a587a382a380a3a0738073a471a371a621)) = box27686_29_gram2359_run0 := by decide +kernel

private theorem box27686_29_gram2359_run : box27686_29_gram2358_left.bind (run row27686Orientation.signs 19 0x81628132826186b996b898b696718621984084a761a587a382a380a3a0738073a471a371a621) = box27686_29_gram2359_run0 :=
  box27686_29_gram2359_run0_eq

def box27686_29_gram2359 : Tree 12 := .close 19 0x81628132826186b996b898b696718621984084a761a587a382a380a3a0738073a471a371a621
private theorem box27686_29_gram2359_checked : box27686_29_gram2359.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2358_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2359_run (by decide +kernel)

private def box27686_29_gram2360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2358_right.bind (run row27686Orientation.signs 32 0x81b6b1a6ba8661a56175b18475a3b193a673a65384a2a38276328461826186218490649086b963b996b8b39898b690a381736352605287a164a196719731503186217621a9409840914086b996b884a798b661a590a352738173807350739143607287a196715371973142314031a6218621a9409840914084a743a761a587a382a390a3a2738173a073807387a175a182a1a471a371a621))).map Grid.toRows)
private def box27686_29_gram2360_run0 : Option (Grid 12) := box27686_29_gram2360_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2360_run0_eq : (box27686_29_gram2358_right.bind (run row27686Orientation.signs 32 0x81b6b1a6ba8661a56175b18475a3b193a673a65384a2a38276328461826186218490649086b963b996b8b39898b690a381736352605287a164a196719731503186217621a9409840914086b996b884a798b661a590a352738173807350739143607287a196715371973142314031a6218621a9409840914084a743a761a587a382a390a3a2738173a073807387a175a182a1a471a371a621)) = box27686_29_gram2360_run0 := by decide +kernel

private def box27686_29_gram2360_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2360_run0.bind (run row27686Orientation.signs 32 0x81b6b1a6ba8661a56175b18475a3b193a673a65384a2a38276328461826186218490649086b963b996b8b39898b690a381736352605287a164a196719731503186217621a9409840914086b996b884a798b661a590a35273))).map Grid.toRows)
private def box27686_29_gram2360_run32 : Option (Grid 12) := box27686_29_gram2360_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2360_run32_eq : (box27686_29_gram2360_run0.bind (run row27686Orientation.signs 32 0x81b6b1a6ba8661a56175b18475a3b193a673a65384a2a38276328461826186218490649086b963b996b8b39898b690a381736352605287a164a196719731503186217621a9409840914086b996b884a798b661a590a35273)) = box27686_29_gram2360_run32 := by decide +kernel

private def box27686_29_gram2360_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2360_run32.bind (run row27686Orientation.signs 12 0x81b6b1a6ba8661a56175b18475a3b193a673a65384a2a382))).map Grid.toRows)
private def box27686_29_gram2360_run64 : Option (Grid 12) := box27686_29_gram2360_run64Rows.map Grid.ofRows
private theorem box27686_29_gram2360_run64_eq : (box27686_29_gram2360_run32.bind (run row27686Orientation.signs 12 0x81b6b1a6ba8661a56175b18475a3b193a673a65384a2a382)) = box27686_29_gram2360_run64 := by decide +kernel

private theorem box27686_29_gram2360_run : box27686_29_gram2358_right.bind (run row27686Orientation.signs 76 0x81b6b1a6ba8661a56175b18475a3b193a673a65384a2a38276328461826186218490649086b963b996b8b39898b690a381736352605287a164a196719731503186217621a9409840914086b996b884a798b661a590a352738173807350739143607287a196715371973142314031a6218621a9409840914084a743a761a587a382a390a3a2738173a073807387a175a182a1a471a371a621) = box27686_29_gram2360_run64 :=
  run_from_eq row27686Orientation.signs 32 44 0x81b6b1a6ba8661a56175b18475a3b193a673a65384a2a38276328461826186218490649086b963b996b8b39898b690a381736352605287a164a196719731503186217621a9409840914086b996b884a798b661a590a352738173807350739143607287a196715371973142314031a6218621a9409840914084a743a761a587a382a390a3a2738173a073807387a175a182a1a471a371a621 box27686_29_gram2360_run0_eq (run_from_eq row27686Orientation.signs 32 12 0x81b6b1a6ba8661a56175b18475a3b193a673a65384a2a38276328461826186218490649086b963b996b8b39898b690a381736352605287a164a196719731503186217621a9409840914086b996b884a798b661a590a35273 box27686_29_gram2360_run32_eq (box27686_29_gram2360_run64_eq))

def box27686_29_gram2360 : Tree 12 := .close 76 0x81b6b1a6ba8661a56175b18475a3b193a673a65384a2a38276328461826186218490649086b963b996b8b39898b690a381736352605287a164a196719731503186217621a9409840914086b996b884a798b661a590a352738173807350739143607287a196715371973142314031a6218621a9409840914084a743a761a587a382a390a3a2738173a073807387a175a182a1a471a371a621
private theorem box27686_29_gram2360_checked : box27686_29_gram2360.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2358_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2360_run (by decide +kernel)

def box27686_29_gram2358 : Tree 12 := .split 37 0x76212130321061a5a27382738173217387a1a6212130321061a58173217387a19731a9402130321081732173914390434031a6212130321043a7a97487a3a2732173a073a37143717031 1 10 (124953344986881) box27686_29_gram2359 box27686_29_gram2360
private theorem box27686_29_gram2358_checked : box27686_29_gram2358.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2352_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2358_run box27686_29_gram2358_left_eq box27686_29_gram2358_right_eq box27686_29_gram2359_checked box27686_29_gram2360_checked

def box27686_29_gram2352 : Tree 12 := .split 1 0xa471 3 7 (27254938469181) box27686_29_gram2353 box27686_29_gram2358
private theorem box27686_29_gram2352_checked : box27686_29_gram2352.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2351_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2352_run box27686_29_gram2352_left_eq box27686_29_gram2352_right_eq box27686_29_gram2353_checked box27686_29_gram2358_checked

private def box27686_29_gram2361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2351_right.bind (run row27686Orientation.signs 23 0x61a5a6212130321061a5a27321739140213032104031a6212130321043a79574a273217375a1a471a37143719731))).map Grid.toRows)
private def box27686_29_gram2361_run0 : Option (Grid 12) := box27686_29_gram2361_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2361_run0_eq : (box27686_29_gram2351_right.bind (run row27686Orientation.signs 23 0x61a5a6212130321061a5a27321739140213032104031a6212130321043a79574a273217375a1a471a37143719731)) = box27686_29_gram2361_run0 := by decide +kernel

private theorem box27686_29_gram2361_run : box27686_29_gram2351_right.bind (run row27686Orientation.signs 23 0x61a5a6212130321061a5a27321739140213032104031a6212130321043a79574a273217375a1a471a37143719731) = box27686_29_gram2361_run0 :=
  box27686_29_gram2361_run0_eq

private def box27686_29_gram2361_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2361_run0 0 0 3 7 (27254938469181) false).map Grid.toRows)
private def box27686_29_gram2361_left : Option (Grid 12) := box27686_29_gram2361_leftRows.map Grid.ofRows
private theorem box27686_29_gram2361_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2361_run0 0 0 3 7 (27254938469181) false = box27686_29_gram2361_left := by decide +kernel

private def box27686_29_gram2361_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2361_run0 0 0 3 7 (27254938469181) true).map Grid.toRows)
private def box27686_29_gram2361_right : Option (Grid 12) := box27686_29_gram2361_rightRows.map Grid.ofRows
private theorem box27686_29_gram2361_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2361_run0 0 0 3 7 (27254938469181) true = box27686_29_gram2361_right := by decide +kernel

private def box27686_29_gram2362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2361_left.bind (run row27686Orientation.signs 32 0x5273526353625371321063b9b376b375b79475a352732173b571a371964021303210b17664a561a575a390a3b783607276327132703287a1a47164715471a37153719731a6217621a3216321a021602191402130321061a5a97475a3a2732173a07397539543b1627132703253714031a6212130321043a761a56175b79475a3a2732173a37153719731a6217621))).map Grid.toRows)
private def box27686_29_gram2362_run0 : Option (Grid 12) := box27686_29_gram2362_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2362_run0_eq : (box27686_29_gram2361_left.bind (run row27686Orientation.signs 32 0x5273526353625371321063b9b376b375b79475a352732173b571a371964021303210b17664a561a575a390a3b783607276327132703287a1a47164715471a37153719731a6217621a3216321a021602191402130321061a5a97475a3a2732173a07397539543b1627132703253714031a6212130321043a761a56175b79475a3a2732173a37153719731a6217621)) = box27686_29_gram2362_run0 := by decide +kernel

private def box27686_29_gram2362_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2362_run0.bind (run row27686Orientation.signs 32 0x5273526353625371321063b9b376b375b79475a352732173b571a371964021303210b17664a561a575a390a3b783607276327132703287a1a47164715471a37153719731a6217621a3216321a021))).map Grid.toRows)
private def box27686_29_gram2362_run32 : Option (Grid 12) := box27686_29_gram2362_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2362_run32_eq : (box27686_29_gram2362_run0.bind (run row27686Orientation.signs 32 0x5273526353625371321063b9b376b375b79475a352732173b571a371964021303210b17664a561a575a390a3b783607276327132703287a1a47164715471a37153719731a6217621a3216321a021)) = box27686_29_gram2362_run32 := by decide +kernel

private def box27686_29_gram2362_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2362_run32.bind (run row27686Orientation.signs 7 0x5273526353625371321063b9b376))).map Grid.toRows)
private def box27686_29_gram2362_run64 : Option (Grid 12) := box27686_29_gram2362_run64Rows.map Grid.ofRows
private theorem box27686_29_gram2362_run64_eq : (box27686_29_gram2362_run32.bind (run row27686Orientation.signs 7 0x5273526353625371321063b9b376)) = box27686_29_gram2362_run64 := by decide +kernel

private theorem box27686_29_gram2362_run : box27686_29_gram2361_left.bind (run row27686Orientation.signs 71 0x5273526353625371321063b9b376b375b79475a352732173b571a371964021303210b17664a561a575a390a3b783607276327132703287a1a47164715471a37153719731a6217621a3216321a021602191402130321061a5a97475a3a2732173a07397539543b1627132703253714031a6212130321043a761a56175b79475a3a2732173a37153719731a6217621) = box27686_29_gram2362_run64 :=
  run_from_eq row27686Orientation.signs 32 39 0x5273526353625371321063b9b376b375b79475a352732173b571a371964021303210b17664a561a575a390a3b783607276327132703287a1a47164715471a37153719731a6217621a3216321a021602191402130321061a5a97475a3a2732173a07397539543b1627132703253714031a6212130321043a761a56175b79475a3a2732173a37153719731a6217621 box27686_29_gram2362_run0_eq (run_from_eq row27686Orientation.signs 32 7 0x5273526353625371321063b9b376b375b79475a352732173b571a371964021303210b17664a561a575a390a3b783607276327132703287a1a47164715471a37153719731a6217621a3216321a021 box27686_29_gram2362_run32_eq (box27686_29_gram2362_run64_eq))

def box27686_29_gram2362 : Tree 12 := .close 71 0x5273526353625371321063b9b376b375b79475a352732173b571a371964021303210b17664a561a575a390a3b783607276327132703287a1a47164715471a37153719731a6217621a3216321a021602191402130321061a5a97475a3a2732173a07397539543b1627132703253714031a6212130321043a761a56175b79475a3a2732173a37153719731a6217621
private theorem box27686_29_gram2362_checked : box27686_29_gram2362.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2361_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2362_run (by decide +kernel)

private def box27686_29_gram2363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2361_right.bind (run row27686Orientation.signs 32 0x61a5a62161a5b7949731a621914061a590a3a273a97482739731a621a02191402130321061a581732173a073975395439143703287a153714031a6212130321043a787a3a2732173a37143717031))).map Grid.toRows)
private def box27686_29_gram2363_run0 : Option (Grid 12) := box27686_29_gram2363_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2363_run0_eq : (box27686_29_gram2361_right.bind (run row27686Orientation.signs 32 0x61a5a62161a5b7949731a621914061a590a3a273a97482739731a621a02191402130321061a581732173a073975395439143703287a153714031a6212130321043a787a3a2732173a37143717031)) = box27686_29_gram2363_run0 := by decide +kernel

private def box27686_29_gram2363_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2363_run0.bind (run row27686Orientation.signs 7 0x61a5a62161a5b7949731a6219140))).map Grid.toRows)
private def box27686_29_gram2363_run32 : Option (Grid 12) := box27686_29_gram2363_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2363_run32_eq : (box27686_29_gram2363_run0.bind (run row27686Orientation.signs 7 0x61a5a62161a5b7949731a6219140)) = box27686_29_gram2363_run32 := by decide +kernel

private theorem box27686_29_gram2363_run : box27686_29_gram2361_right.bind (run row27686Orientation.signs 39 0x61a5a62161a5b7949731a621914061a590a3a273a97482739731a621a02191402130321061a581732173a073975395439143703287a153714031a6212130321043a787a3a2732173a37143717031) = box27686_29_gram2363_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x61a5a62161a5b7949731a621914061a590a3a273a97482739731a621a02191402130321061a581732173a073975395439143703287a153714031a6212130321043a787a3a2732173a37143717031 box27686_29_gram2363_run0_eq (box27686_29_gram2363_run32_eq)

private def box27686_29_gram2363_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2363_run32 0 0 1 10 (124953344986881) false).map Grid.toRows)
private def box27686_29_gram2363_left : Option (Grid 12) := box27686_29_gram2363_leftRows.map Grid.ofRows
private theorem box27686_29_gram2363_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2363_run32 0 0 1 10 (124953344986881) false = box27686_29_gram2363_left := by decide +kernel

private def box27686_29_gram2363_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2363_run32 0 0 1 10 (124953344986881) true).map Grid.toRows)
private def box27686_29_gram2363_right : Option (Grid 12) := box27686_29_gram2363_rightRows.map Grid.ofRows
private theorem box27686_29_gram2363_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2363_run32 0 0 1 10 (124953344986881) true = box27686_29_gram2363_right := by decide +kernel

private def box27686_29_gram2364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2363_left.bind (run row27686Orientation.signs 32 0x21b6b265b593b193b283b381b17661a5b17581739543b781b5715371a6219540b17661a5b17587a375a382a390a3b783a27352735073b162763287a175a154a1a471a371a62176216321))).map Grid.toRows)
private def box27686_29_gram2364_run0 : Option (Grid 12) := box27686_29_gram2364_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2364_run0_eq : (box27686_29_gram2363_left.bind (run row27686Orientation.signs 32 0x21b6b265b593b193b283b381b17661a5b17581739543b781b5715371a6219540b17661a5b17587a375a382a390a3b783a27352735073b162763287a175a154a1a471a371a62176216321)) = box27686_29_gram2364_run0 := by decide +kernel

private def box27686_29_gram2364_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2364_run0.bind (run row27686Orientation.signs 5 0x21b6b265b593b193b283))).map Grid.toRows)
private def box27686_29_gram2364_run32 : Option (Grid 12) := box27686_29_gram2364_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2364_run32_eq : (box27686_29_gram2364_run0.bind (run row27686Orientation.signs 5 0x21b6b265b593b193b283)) = box27686_29_gram2364_run32 := by decide +kernel

private theorem box27686_29_gram2364_run : box27686_29_gram2363_left.bind (run row27686Orientation.signs 37 0x21b6b265b593b193b283b381b17661a5b17581739543b781b5715371a6219540b17661a5b17587a375a382a390a3b783a27352735073b162763287a175a154a1a471a371a62176216321) = box27686_29_gram2364_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x21b6b265b593b193b283b381b17661a5b17581739543b781b5715371a6219540b17661a5b17587a375a382a390a3b783a27352735073b162763287a175a154a1a471a371a62176216321 box27686_29_gram2364_run0_eq (box27686_29_gram2364_run32_eq)

def box27686_29_gram2364 : Tree 12 := .close 37 0x21b6b265b593b193b283b381b17661a5b17581739543b781b5715371a6219540b17661a5b17587a375a382a390a3b783a27352735073b162763287a175a154a1a471a371a62176216321
private theorem box27686_29_gram2364_checked : box27686_29_gram2364.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2363_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2364_run (by decide +kernel)

private def box27686_29_gram2365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2363_right.bind (run row27686Orientation.signs 32 0x76535362763263b9b376b375b78387a1b781b571762163219640b17664a561a5b375b79490a3b1935273817391436072b381b5716471537197314031a6217621a0216021914043a7b17661a5b17587a390a3b783a2738173b162763287a175a154a1a471a371a62176216321))).map Grid.toRows)
private def box27686_29_gram2365_run0 : Option (Grid 12) := box27686_29_gram2365_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2365_run0_eq : (box27686_29_gram2363_right.bind (run row27686Orientation.signs 32 0x76535362763263b9b376b375b78387a1b781b571762163219640b17664a561a5b375b79490a3b1935273817391436072b381b5716471537197314031a6217621a0216021914043a7b17661a5b17587a390a3b783a2738173b162763287a175a154a1a471a371a62176216321)) = box27686_29_gram2365_run0 := by decide +kernel

private def box27686_29_gram2365_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2365_run0.bind (run row27686Orientation.signs 22 0x76535362763263b9b376b375b78387a1b781b571762163219640b17664a561a5b375b79490a3b19352738173))).map Grid.toRows)
private def box27686_29_gram2365_run32 : Option (Grid 12) := box27686_29_gram2365_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2365_run32_eq : (box27686_29_gram2365_run0.bind (run row27686Orientation.signs 22 0x76535362763263b9b376b375b78387a1b781b571762163219640b17664a561a5b375b79490a3b19352738173)) = box27686_29_gram2365_run32 := by decide +kernel

private theorem box27686_29_gram2365_run : box27686_29_gram2363_right.bind (run row27686Orientation.signs 54 0x76535362763263b9b376b375b78387a1b781b571762163219640b17664a561a5b375b79490a3b1935273817391436072b381b5716471537197314031a6217621a0216021914043a7b17661a5b17587a390a3b783a2738173b162763287a175a154a1a471a371a62176216321) = box27686_29_gram2365_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x76535362763263b9b376b375b78387a1b781b571762163219640b17664a561a5b375b79490a3b1935273817391436072b381b5716471537197314031a6217621a0216021914043a7b17661a5b17587a390a3b783a2738173b162763287a175a154a1a471a371a62176216321 box27686_29_gram2365_run0_eq (box27686_29_gram2365_run32_eq)

def box27686_29_gram2365 : Tree 12 := .close 54 0x76535362763263b9b376b375b78387a1b781b571762163219640b17664a561a5b375b79490a3b1935273817391436072b381b5716471537197314031a6217621a0216021914043a7b17661a5b17587a390a3b783a2738173b162763287a175a154a1a471a371a62176216321
private theorem box27686_29_gram2365_checked : box27686_29_gram2365.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2363_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2365_run (by decide +kernel)

def box27686_29_gram2363 : Tree 12 := .split 39 0x61a5a62161a5b7949731a621914061a590a3a273a97482739731a621a02191402130321061a581732173a073975395439143703287a153714031a6212130321043a787a3a2732173a37143717031 1 10 (124953344986881) box27686_29_gram2364 box27686_29_gram2365
private theorem box27686_29_gram2363_checked : box27686_29_gram2363.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2361_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2363_run box27686_29_gram2363_left_eq box27686_29_gram2363_right_eq box27686_29_gram2364_checked box27686_29_gram2365_checked

def box27686_29_gram2361 : Tree 12 := .split 23 0x61a5a6212130321061a5a27321739140213032104031a6212130321043a79574a273217375a1a471a37143719731 3 7 (27254938469181) box27686_29_gram2362 box27686_29_gram2363
private theorem box27686_29_gram2361_checked : box27686_29_gram2361.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2351_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2361_run box27686_29_gram2361_left_eq box27686_29_gram2361_right_eq box27686_29_gram2362_checked box27686_29_gram2363_checked

def box27686_29_gram2351 : Tree 12 := .split 5 0x9140403143a754a1a471 1 7 (-40357871039510) box27686_29_gram2352 box27686_29_gram2361
theorem box27686_29_gram2351_checked : box27686_29_gram2351.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2350_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2351_run box27686_29_gram2351_left_eq box27686_29_gram2351_right_eq box27686_29_gram2352_checked box27686_29_gram2361_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
