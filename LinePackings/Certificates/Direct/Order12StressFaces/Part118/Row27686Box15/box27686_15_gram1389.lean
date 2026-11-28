module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box15.Bounds

/-! # Gram checks for row 27686 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_15_gram1389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1381_right.bind (run row27686Orientation.signs 4 0x857187a175a15471))).map Grid.toRows)
private def box27686_15_gram1389_run0 : Option (Grid 12) := box27686_15_gram1389_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1389_run0_eq : (box27686_15_gram1381_right.bind (run row27686Orientation.signs 4 0x857187a175a15471)) = box27686_15_gram1389_run0 := by decide +kernel

private theorem box27686_15_gram1389_run : box27686_15_gram1381_right.bind (run row27686Orientation.signs 4 0x857187a175a15471) = box27686_15_gram1389_run0 :=
  box27686_15_gram1389_run0_eq

private def box27686_15_gram1389_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1389_run0 0 0 3 7 (123081713476176) false).map Grid.toRows)
private def box27686_15_gram1389_left : Option (Grid 12) := box27686_15_gram1389_leftRows.map Grid.ofRows
private theorem box27686_15_gram1389_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1389_run0 0 0 3 7 (123081713476176) false = box27686_15_gram1389_left := by decide +kernel

private def box27686_15_gram1389_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1389_run0 0 0 3 7 (123081713476176) true).map Grid.toRows)
private def box27686_15_gram1389_right : Option (Grid 12) := box27686_15_gram1389_rightRows.map Grid.ofRows
private theorem box27686_15_gram1389_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1389_run0 0 0 3 7 (123081713476176) true = box27686_15_gram1389_right := by decide +kernel

private def box27686_15_gram1390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1389_left.bind (run row27686Orientation.signs 10 0x213032709830923032a7a2738073a072a3717031))).map Grid.toRows)
private def box27686_15_gram1390_run0 : Option (Grid 12) := box27686_15_gram1390_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1390_run0_eq : (box27686_15_gram1389_left.bind (run row27686Orientation.signs 10 0x213032709830923032a7a2738073a072a3717031)) = box27686_15_gram1390_run0 := by decide +kernel

private theorem box27686_15_gram1390_run : box27686_15_gram1389_left.bind (run row27686Orientation.signs 10 0x213032709830923032a7a2738073a072a3717031) = box27686_15_gram1390_run0 :=
  box27686_15_gram1390_run0_eq

private def box27686_15_gram1390_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1390_run0 0 0 1 10 (102650048262244) false).map Grid.toRows)
private def box27686_15_gram1390_left : Option (Grid 12) := box27686_15_gram1390_leftRows.map Grid.ofRows
private theorem box27686_15_gram1390_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1390_run0 0 0 1 10 (102650048262244) false = box27686_15_gram1390_left := by decide +kernel

private def box27686_15_gram1390_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1390_run0 0 0 1 10 (102650048262244) true).map Grid.toRows)
private def box27686_15_gram1390_right : Option (Grid 12) := box27686_15_gram1390_rightRows.map Grid.ofRows
private theorem box27686_15_gram1390_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1390_run0 0 0 1 10 (102650048262244) true = box27686_15_gram1390_right := by decide +kernel

private def box27686_15_gram1391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1390_left.bind (run row27686Orientation.signs 6 0x4051a983507375a154a1a471))).map Grid.toRows)
private def box27686_15_gram1391_run0 : Option (Grid 12) := box27686_15_gram1391_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1391_run0_eq : (box27686_15_gram1390_left.bind (run row27686Orientation.signs 6 0x4051a983507375a154a1a471)) = box27686_15_gram1391_run0 := by decide +kernel

private theorem box27686_15_gram1391_run : box27686_15_gram1390_left.bind (run row27686Orientation.signs 6 0x4051a983507375a154a1a471) = box27686_15_gram1391_run0 :=
  box27686_15_gram1391_run0_eq

private def box27686_15_gram1391_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1391_run0 0 0 1 7 (-29659153063163) false).map Grid.toRows)
private def box27686_15_gram1391_left : Option (Grid 12) := box27686_15_gram1391_leftRows.map Grid.ofRows
private theorem box27686_15_gram1391_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1391_run0 0 0 1 7 (-29659153063163) false = box27686_15_gram1391_left := by decide +kernel

private def box27686_15_gram1391_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1391_run0 0 0 1 7 (-29659153063163) true).map Grid.toRows)
private def box27686_15_gram1391_right : Option (Grid 12) := box27686_15_gram1391_rightRows.map Grid.ofRows
private theorem box27686_15_gram1391_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1391_run0 0 0 1 7 (-29659153063163) true = box27686_15_gram1391_right := by decide +kernel

private def box27686_15_gram1392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1391_left.bind (run row27686Orientation.signs 32 0x70627680864086b996b86084649242a09840864086b996b864539672637284a092a08490a9809840864086b996b880739753645390437692967287a1a2719541403184a092a08490a980a94098408640213063208173807397536453914390436472637287a142a1547153714371a271765140519541503184a0849032709830213084a743a742a732a797838173a07380739143a072607287a175a1a4715471a37163715371437187317031))).map Grid.toRows)
private def box27686_15_gram1392_run0 : Option (Grid 12) := box27686_15_gram1392_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1392_run0_eq : (box27686_15_gram1391_left.bind (run row27686Orientation.signs 32 0x70627680864086b996b86084649242a09840864086b996b864539672637284a092a08490a9809840864086b996b880739753645390437692967287a1a2719541403184a092a08490a980a94098408640213063208173807397536453914390436472637287a142a1547153714371a271765140519541503184a0849032709830213084a743a742a732a797838173a07380739143a072607287a175a1a4715471a37163715371437187317031)) = box27686_15_gram1392_run0 := by decide +kernel

private def box27686_15_gram1392_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1392_run0.bind (run row27686Orientation.signs 32 0x70627680864086b996b86084649242a09840864086b996b864539672637284a092a08490a9809840864086b996b880739753645390437692967287a1a2719541403184a092a08490a980a94098408640213063208173807397536453914390436472637287a142a154715371))).map Grid.toRows)
private def box27686_15_gram1392_run32 : Option (Grid 12) := box27686_15_gram1392_run32Rows.map Grid.ofRows
private theorem box27686_15_gram1392_run32_eq : (box27686_15_gram1392_run0.bind (run row27686Orientation.signs 32 0x70627680864086b996b86084649242a09840864086b996b864539672637284a092a08490a9809840864086b996b880739753645390437692967287a1a2719541403184a092a08490a980a94098408640213063208173807397536453914390436472637287a142a154715371)) = box27686_15_gram1392_run32 := by decide +kernel

private def box27686_15_gram1392_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1392_run32.bind (run row27686Orientation.signs 22 0x70627680864086b996b86084649242a09840864086b996b864539672637284a092a08490a9809840864086b9))).map Grid.toRows)
private def box27686_15_gram1392_run64 : Option (Grid 12) := box27686_15_gram1392_run64Rows.map Grid.ofRows
private theorem box27686_15_gram1392_run64_eq : (box27686_15_gram1392_run32.bind (run row27686Orientation.signs 22 0x70627680864086b996b86084649242a09840864086b996b864539672637284a092a08490a9809840864086b9)) = box27686_15_gram1392_run64 := by decide +kernel

private theorem box27686_15_gram1392_run : box27686_15_gram1391_left.bind (run row27686Orientation.signs 86 0x70627680864086b996b86084649242a09840864086b996b864539672637284a092a08490a9809840864086b996b880739753645390437692967287a1a2719541403184a092a08490a980a94098408640213063208173807397536453914390436472637287a142a1547153714371a271765140519541503184a0849032709830213084a743a742a732a797838173a07380739143a072607287a175a1a4715471a37163715371437187317031) = box27686_15_gram1392_run64 :=
  run_from_eq row27686Orientation.signs 32 54 0x70627680864086b996b86084649242a09840864086b996b864539672637284a092a08490a9809840864086b996b880739753645390437692967287a1a2719541403184a092a08490a980a94098408640213063208173807397536453914390436472637287a142a1547153714371a271765140519541503184a0849032709830213084a743a742a732a797838173a07380739143a072607287a175a1a4715471a37163715371437187317031 box27686_15_gram1392_run0_eq (run_from_eq row27686Orientation.signs 32 22 0x70627680864086b996b86084649242a09840864086b996b864539672637284a092a08490a9809840864086b996b880739753645390437692967287a1a2719541403184a092a08490a980a94098408640213063208173807397536453914390436472637287a142a154715371 box27686_15_gram1392_run32_eq (box27686_15_gram1392_run64_eq))

def box27686_15_gram1392 : Tree 12 := .close 86 0x70627680864086b996b86084649242a09840864086b996b864539672637284a092a08490a9809840864086b996b880739753645390437692967287a1a2719541403184a092a08490a980a94098408640213063208173807397536453914390436472637287a142a1547153714371a271765140519541503184a0849032709830213084a743a742a732a797838173a07380739143a072607287a175a1a4715471a37163715371437187317031
private theorem box27686_15_gram1392_checked : box27686_15_gram1392.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1391_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1392_run (by decide +kernel)

private def box27686_15_gram1393_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1391_right.bind (run row27686Orientation.signs 32 0x862182a02130321086b996b821a798b6967586756175978386718571a2719541762198302130321021a7857376929672615287a152a1a2715271923192a02130321032a721a7a9838173a073807391439043a07287a175a1a9715471a37153714371a2717651974197317031))).map Grid.toRows)
private def box27686_15_gram1393_run0 : Option (Grid 12) := box27686_15_gram1393_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1393_run0_eq : (box27686_15_gram1391_right.bind (run row27686Orientation.signs 32 0x862182a02130321086b996b821a798b6967586756175978386718571a2719541762198302130321021a7857376929672615287a152a1a2715271923192a02130321032a721a7a9838173a073807391439043a07287a175a1a9715471a37153714371a2717651974197317031)) = box27686_15_gram1393_run0 := by decide +kernel

private def box27686_15_gram1393_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1393_run0.bind (run row27686Orientation.signs 22 0x862182a02130321086b996b821a798b6967586756175978386718571a2719541762198302130321021a78573))).map Grid.toRows)
private def box27686_15_gram1393_run32 : Option (Grid 12) := box27686_15_gram1393_run32Rows.map Grid.ofRows
private theorem box27686_15_gram1393_run32_eq : (box27686_15_gram1393_run0.bind (run row27686Orientation.signs 22 0x862182a02130321086b996b821a798b6967586756175978386718571a2719541762198302130321021a78573)) = box27686_15_gram1393_run32 := by decide +kernel

private theorem box27686_15_gram1393_run : box27686_15_gram1391_right.bind (run row27686Orientation.signs 54 0x862182a02130321086b996b821a798b6967586756175978386718571a2719541762198302130321021a7857376929672615287a152a1a2715271923192a02130321032a721a7a9838173a073807391439043a07287a175a1a9715471a37153714371a2717651974197317031) = box27686_15_gram1393_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x862182a02130321086b996b821a798b6967586756175978386718571a2719541762198302130321021a7857376929672615287a152a1a2715271923192a02130321032a721a7a9838173a073807391439043a07287a175a1a9715471a37153714371a2717651974197317031 box27686_15_gram1393_run0_eq (box27686_15_gram1393_run32_eq)

def box27686_15_gram1393 : Tree 12 := .close 54 0x862182a02130321086b996b821a798b6967586756175978386718571a2719541762198302130321021a7857376929672615287a152a1a2715271923192a02130321032a721a7a9838173a073807391439043a07287a175a1a9715471a37153714371a2717651974197317031
private theorem box27686_15_gram1393_checked : box27686_15_gram1393.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1391_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1393_run (by decide +kernel)

def box27686_15_gram1391 : Tree 12 := .split 6 0x4051a983507375a154a1a471 1 7 (-29659153063163) box27686_15_gram1392 box27686_15_gram1393
private theorem box27686_15_gram1391_checked : box27686_15_gram1391.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1390_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1391_run box27686_15_gram1391_left_eq box27686_15_gram1391_right_eq box27686_15_gram1392_checked box27686_15_gram1393_checked

private def box27686_15_gram1394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1390_right.bind (run row27686Orientation.signs 32 0x87328271826182302130321086b996b832a721a798b696758675617587a39753a37286719571a271954185417621a32184a084902130321021a79753914376a2615252a1a2715271a05140519541503184a02130321021a75371a2719830213043a732a721a79783a0738073507387a185a175a154a1a471a371a271))).map Grid.toRows)
private def box27686_15_gram1394_run0 : Option (Grid 12) := box27686_15_gram1394_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1394_run0_eq : (box27686_15_gram1390_right.bind (run row27686Orientation.signs 32 0x87328271826182302130321086b996b832a721a798b696758675617587a39753a37286719571a271954185417621a32184a084902130321021a79753914376a2615252a1a2715271a05140519541503184a02130321021a75371a2719830213043a732a721a79783a0738073507387a185a175a154a1a471a371a271)) = box27686_15_gram1394_run0 := by decide +kernel

private def box27686_15_gram1394_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1394_run0.bind (run row27686Orientation.signs 30 0x87328271826182302130321086b996b832a721a798b696758675617587a39753a37286719571a271954185417621a32184a084902130321021a79753))).map Grid.toRows)
private def box27686_15_gram1394_run32 : Option (Grid 12) := box27686_15_gram1394_run32Rows.map Grid.ofRows
private theorem box27686_15_gram1394_run32_eq : (box27686_15_gram1394_run0.bind (run row27686Orientation.signs 30 0x87328271826182302130321086b996b832a721a798b696758675617587a39753a37286719571a271954185417621a32184a084902130321021a79753)) = box27686_15_gram1394_run32 := by decide +kernel

private theorem box27686_15_gram1394_run : box27686_15_gram1390_right.bind (run row27686Orientation.signs 62 0x87328271826182302130321086b996b832a721a798b696758675617587a39753a37286719571a271954185417621a32184a084902130321021a79753914376a2615252a1a2715271a05140519541503184a02130321021a75371a2719830213043a732a721a79783a0738073507387a185a175a154a1a471a371a271) = box27686_15_gram1394_run32 :=
  run_from_eq row27686Orientation.signs 32 30 0x87328271826182302130321086b996b832a721a798b696758675617587a39753a37286719571a271954185417621a32184a084902130321021a79753914376a2615252a1a2715271a05140519541503184a02130321021a75371a2719830213043a732a721a79783a0738073507387a185a175a154a1a471a371a271 box27686_15_gram1394_run0_eq (box27686_15_gram1394_run32_eq)

def box27686_15_gram1394 : Tree 12 := .close 62 0x87328271826182302130321086b996b832a721a798b696758675617587a39753a37286719571a271954185417621a32184a084902130321021a79753914376a2615252a1a2715271a05140519541503184a02130321021a75371a2719830213043a732a721a79783a0738073507387a185a175a154a1a471a371a271
private theorem box27686_15_gram1394_checked : box27686_15_gram1394.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1390_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1394_run (by decide +kernel)

def box27686_15_gram1390 : Tree 12 := .split 10 0x213032709830923032a7a2738073a072a3717031 1 10 (102650048262244) box27686_15_gram1391 box27686_15_gram1394
private theorem box27686_15_gram1390_checked : box27686_15_gram1390.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1389_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1390_run box27686_15_gram1390_left_eq box27686_15_gram1390_right_eq box27686_15_gram1391_checked box27686_15_gram1394_checked

private def box27686_15_gram1395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1389_right.bind (run row27686Orientation.signs 11 0x2130321021303210213032a7a2739273a37187317031))).map Grid.toRows)
private def box27686_15_gram1395_run0 : Option (Grid 12) := box27686_15_gram1395_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1395_run0_eq : (box27686_15_gram1389_right.bind (run row27686Orientation.signs 11 0x2130321021303210213032a7a2739273a37187317031)) = box27686_15_gram1395_run0 := by decide +kernel

private theorem box27686_15_gram1395_run : box27686_15_gram1389_right.bind (run row27686Orientation.signs 11 0x2130321021303210213032a7a2739273a37187317031) = box27686_15_gram1395_run0 :=
  box27686_15_gram1395_run0_eq

private def box27686_15_gram1395_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1395_run0 0 0 1 10 (102650048262244) false).map Grid.toRows)
private def box27686_15_gram1395_left : Option (Grid 12) := box27686_15_gram1395_leftRows.map Grid.ofRows
private theorem box27686_15_gram1395_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1395_run0 0 0 1 10 (102650048262244) false = box27686_15_gram1395_left := by decide +kernel

private def box27686_15_gram1395_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1395_run0 0 0 1 10 (102650048262244) true).map Grid.toRows)
private def box27686_15_gram1395_right : Option (Grid 12) := box27686_15_gram1395_rightRows.map Grid.ofRows
private theorem box27686_15_gram1395_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1395_run0 0 0 1 10 (102650048262244) true = box27686_15_gram1395_right := by decide +kernel

private def box27686_15_gram1396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1395_left.bind (run row27686Orientation.signs 31 0x4031602176929672923192a084904390a98061209783914390436072a0817081a9719731403184a0a980983043a78173a073807376a287a1a471a371a271))).map Grid.toRows)
private def box27686_15_gram1396_run0 : Option (Grid 12) := box27686_15_gram1396_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1396_run0_eq : (box27686_15_gram1395_left.bind (run row27686Orientation.signs 31 0x4031602176929672923192a084904390a98061209783914390436072a0817081a9719731403184a0a980983043a78173a073807376a287a1a471a371a271)) = box27686_15_gram1396_run0 := by decide +kernel

private theorem box27686_15_gram1396_run : box27686_15_gram1395_left.bind (run row27686Orientation.signs 31 0x4031602176929672923192a084904390a98061209783914390436072a0817081a9719731403184a0a980983043a78173a073807376a287a1a471a371a271) = box27686_15_gram1396_run0 :=
  box27686_15_gram1396_run0_eq

private def box27686_15_gram1396_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1396_run0 0 0 1 7 (-29659153063163) false).map Grid.toRows)
private def box27686_15_gram1396_left : Option (Grid 12) := box27686_15_gram1396_leftRows.map Grid.ofRows
private theorem box27686_15_gram1396_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1396_run0 0 0 1 7 (-29659153063163) false = box27686_15_gram1396_left := by decide +kernel

private def box27686_15_gram1396_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1396_run0 0 0 1 7 (-29659153063163) true).map Grid.toRows)
private def box27686_15_gram1396_right : Option (Grid 12) := box27686_15_gram1396_rightRows.map Grid.ofRows
private theorem box27686_15_gram1396_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1396_run0 0 0 1 7 (-29659153063163) true = box27686_15_gram1396_right := by decide +kernel

private def box27686_15_gram1397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1396_left.bind (run row27686Orientation.signs 32 0x86426471827142718261762184a08490648086402130321086b996b821a7617586738073645376929672647260726352615287a152a142a170814081847154715371a271827152719731923192a0a980984021306320321084a742a732a721a797838173a07380739143904376929672607287a175a1a471a37163714371a271973187317031))).map Grid.toRows)
private def box27686_15_gram1397_run0 : Option (Grid 12) := box27686_15_gram1397_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1397_run0_eq : (box27686_15_gram1396_left.bind (run row27686Orientation.signs 32 0x86426471827142718261762184a08490648086402130321086b996b821a7617586738073645376929672647260726352615287a152a142a170814081847154715371a271827152719731923192a0a980984021306320321084a742a732a721a797838173a07380739143904376929672607287a175a1a471a37163714371a271973187317031)) = box27686_15_gram1397_run0 := by decide +kernel

private def box27686_15_gram1397_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1397_run0.bind (run row27686Orientation.signs 32 0x86426471827142718261762184a08490648086402130321086b996b821a7617586738073645376929672647260726352615287a152a142a170814081847154715371a2718271))).map Grid.toRows)
private def box27686_15_gram1397_run32 : Option (Grid 12) := box27686_15_gram1397_run32Rows.map Grid.ofRows
private theorem box27686_15_gram1397_run32_eq : (box27686_15_gram1397_run0.bind (run row27686Orientation.signs 32 0x86426471827142718261762184a08490648086402130321086b996b821a7617586738073645376929672647260726352615287a152a142a170814081847154715371a2718271)) = box27686_15_gram1397_run32 := by decide +kernel

private def box27686_15_gram1397_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1397_run32.bind (run row27686Orientation.signs 3 0x864264718271))).map Grid.toRows)
private def box27686_15_gram1397_run64 : Option (Grid 12) := box27686_15_gram1397_run64Rows.map Grid.ofRows
private theorem box27686_15_gram1397_run64_eq : (box27686_15_gram1397_run32.bind (run row27686Orientation.signs 3 0x864264718271)) = box27686_15_gram1397_run64 := by decide +kernel

private theorem box27686_15_gram1397_run : box27686_15_gram1396_left.bind (run row27686Orientation.signs 67 0x86426471827142718261762184a08490648086402130321086b996b821a7617586738073645376929672647260726352615287a152a142a170814081847154715371a271827152719731923192a0a980984021306320321084a742a732a721a797838173a07380739143904376929672607287a175a1a471a37163714371a271973187317031) = box27686_15_gram1397_run64 :=
  run_from_eq row27686Orientation.signs 32 35 0x86426471827142718261762184a08490648086402130321086b996b821a7617586738073645376929672647260726352615287a152a142a170814081847154715371a271827152719731923192a0a980984021306320321084a742a732a721a797838173a07380739143904376929672607287a175a1a471a37163714371a271973187317031 box27686_15_gram1397_run0_eq (run_from_eq row27686Orientation.signs 32 3 0x86426471827142718261762184a08490648086402130321086b996b821a7617586738073645376929672647260726352615287a152a142a170814081847154715371a2718271 box27686_15_gram1397_run32_eq (box27686_15_gram1397_run64_eq))

def box27686_15_gram1397 : Tree 12 := .close 67 0x86426471827142718261762184a08490648086402130321086b996b821a7617586738073645376929672647260726352615287a152a142a170814081847154715371a271827152719731923192a0a980984021306320321084a742a732a721a797838173a07380739143904376929672607287a175a1a471a37163714371a271973187317031
private theorem box27686_15_gram1397_checked : box27686_15_gram1397.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1396_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1397_run (by decide +kernel)

private def box27686_15_gram1398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1396_right.bind (run row27686Orientation.signs 32 0xa09898b6967586738073904387a270a2a0726352a03252a1a9719571a27182717621a3218230213063206120321032a721a7607275a1a37163714371a271974197317031))).map Grid.toRows)
private def box27686_15_gram1398_run0 : Option (Grid 12) := box27686_15_gram1398_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1398_run0_eq : (box27686_15_gram1396_right.bind (run row27686Orientation.signs 32 0xa09898b6967586738073904387a270a2a0726352a03252a1a9719571a27182717621a3218230213063206120321032a721a7607275a1a37163714371a271974197317031)) = box27686_15_gram1398_run0 := by decide +kernel

private def box27686_15_gram1398_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1398_run0.bind (run row27686Orientation.signs 2 0xa09898b6))).map Grid.toRows)
private def box27686_15_gram1398_run32 : Option (Grid 12) := box27686_15_gram1398_run32Rows.map Grid.ofRows
private theorem box27686_15_gram1398_run32_eq : (box27686_15_gram1398_run0.bind (run row27686Orientation.signs 2 0xa09898b6)) = box27686_15_gram1398_run32 := by decide +kernel

private theorem box27686_15_gram1398_run : box27686_15_gram1396_right.bind (run row27686Orientation.signs 34 0xa09898b6967586738073904387a270a2a0726352a03252a1a9719571a27182717621a3218230213063206120321032a721a7607275a1a37163714371a271974197317031) = box27686_15_gram1398_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0xa09898b6967586738073904387a270a2a0726352a03252a1a9719571a27182717621a3218230213063206120321032a721a7607275a1a37163714371a271974197317031 box27686_15_gram1398_run0_eq (box27686_15_gram1398_run32_eq)

def box27686_15_gram1398 : Tree 12 := .close 34 0xa09898b6967586738073904387a270a2a0726352a03252a1a9719571a27182717621a3218230213063206120321032a721a7607275a1a37163714371a271974197317031
private theorem box27686_15_gram1398_checked : box27686_15_gram1398.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1396_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1398_run (by decide +kernel)

def box27686_15_gram1396 : Tree 12 := .split 31 0x4031602176929672923192a084904390a98061209783914390436072a0817081a9719731403184a0a980983043a78173a073807376a287a1a471a371a271 1 7 (-29659153063163) box27686_15_gram1397 box27686_15_gram1398
private theorem box27686_15_gram1396_checked : box27686_15_gram1396.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1395_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1396_run box27686_15_gram1396_left_eq box27686_15_gram1396_right_eq box27686_15_gram1397_checked box27686_15_gram1398_checked

private def box27686_15_gram1399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1395_right.bind (run row27686Orientation.signs 9 0x321021a7a2712130321032a721a7a371a271))).map Grid.toRows)
private def box27686_15_gram1399_run0 : Option (Grid 12) := box27686_15_gram1399_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1399_run0_eq : (box27686_15_gram1395_right.bind (run row27686Orientation.signs 9 0x321021a7a2712130321032a721a7a371a271)) = box27686_15_gram1399_run0 := by decide +kernel

private theorem box27686_15_gram1399_run : box27686_15_gram1395_right.bind (run row27686Orientation.signs 9 0x321021a7a2712130321032a721a7a371a271) = box27686_15_gram1399_run0 :=
  box27686_15_gram1399_run0_eq

def box27686_15_gram1399 : Tree 12 := .close 9 0x321021a7a2712130321032a721a7a371a271
private theorem box27686_15_gram1399_checked : box27686_15_gram1399.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1395_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1399_run (by decide +kernel)

def box27686_15_gram1395 : Tree 12 := .split 11 0x2130321021303210213032a7a2739273a37187317031 1 10 (102650048262244) box27686_15_gram1396 box27686_15_gram1399
private theorem box27686_15_gram1395_checked : box27686_15_gram1395.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1389_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1395_run box27686_15_gram1395_left_eq box27686_15_gram1395_right_eq box27686_15_gram1396_checked box27686_15_gram1399_checked

def box27686_15_gram1389 : Tree 12 := .split 4 0x857187a175a15471 3 7 (123081713476176) box27686_15_gram1390 box27686_15_gram1395
theorem box27686_15_gram1389_checked : box27686_15_gram1389.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1381_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1389_run box27686_15_gram1389_left_eq box27686_15_gram1389_right_eq box27686_15_gram1390_checked box27686_15_gram1395_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
