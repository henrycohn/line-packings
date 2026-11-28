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
private def box27686_15_gram628_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram627_left.bind (run row27686Orientation.signs 4 0xa2733270a3717031))).map Grid.toRows)
private def box27686_15_gram628_run0 : Option (Grid 12) := box27686_15_gram628_run0Rows.map Grid.ofRows
private theorem box27686_15_gram628_run0_eq : (box27686_15_gram627_left.bind (run row27686Orientation.signs 4 0xa2733270a3717031)) = box27686_15_gram628_run0 := by decide +kernel

private theorem box27686_15_gram628_run : box27686_15_gram627_left.bind (run row27686Orientation.signs 4 0xa2733270a3717031) = box27686_15_gram628_run0 :=
  box27686_15_gram628_run0_eq

private def box27686_15_gram628_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram628_run0 0 0 1 7 (-44820424855727) false).map Grid.toRows)
private def box27686_15_gram628_left : Option (Grid 12) := box27686_15_gram628_leftRows.map Grid.ofRows
private theorem box27686_15_gram628_left_eq : splitChild? row27686Orientation.signs box27686_15_gram628_run0 0 0 1 7 (-44820424855727) false = box27686_15_gram628_left := by decide +kernel

private def box27686_15_gram628_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram628_run0 0 0 1 7 (-44820424855727) true).map Grid.toRows)
private def box27686_15_gram628_right : Option (Grid 12) := box27686_15_gram628_rightRows.map Grid.ofRows
private theorem box27686_15_gram628_right_eq : splitChild? row27686Orientation.signs box27686_15_gram628_run0 0 0 1 7 (-44820424855727) true = box27686_15_gram628_right := by decide +kernel

private def box27686_15_gram629_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram628_left.bind (run row27686Orientation.signs 10 0x7032213032102173213032102173321021732130))).map Grid.toRows)
private def box27686_15_gram629_run0 : Option (Grid 12) := box27686_15_gram629_run0Rows.map Grid.ofRows
private theorem box27686_15_gram629_run0_eq : (box27686_15_gram628_left.bind (run row27686Orientation.signs 10 0x7032213032102173213032102173321021732130)) = box27686_15_gram629_run0 := by decide +kernel

private theorem box27686_15_gram629_run : box27686_15_gram628_left.bind (run row27686Orientation.signs 10 0x7032213032102173213032102173321021732130) = box27686_15_gram629_run0 :=
  box27686_15_gram629_run0_eq

private def box27686_15_gram629_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram629_run0 0 0 1 10 (91084123580941) false).map Grid.toRows)
private def box27686_15_gram629_left : Option (Grid 12) := box27686_15_gram629_leftRows.map Grid.ofRows
private theorem box27686_15_gram629_left_eq : splitChild? row27686Orientation.signs box27686_15_gram629_run0 0 0 1 10 (91084123580941) false = box27686_15_gram629_left := by decide +kernel

private def box27686_15_gram629_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram629_run0 0 0 1 10 (91084123580941) true).map Grid.toRows)
private def box27686_15_gram629_right : Option (Grid 12) := box27686_15_gram629_rightRows.map Grid.ofRows
private theorem box27686_15_gram629_right_eq : splitChild? row27686Orientation.signs box27686_15_gram629_run0 0 0 1 10 (91084123580941) true = box27686_15_gram629_right := by decide +kernel

private def box27686_15_gram630_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram629_left.bind (run row27686Orientation.signs 26 0xb1939783b39887a14391981091749783817387a19731981091749783817387a1984084a78173807387a18471817387a175a1a471))).map Grid.toRows)
private def box27686_15_gram630_run0 : Option (Grid 12) := box27686_15_gram630_run0Rows.map Grid.ofRows
private theorem box27686_15_gram630_run0_eq : (box27686_15_gram629_left.bind (run row27686Orientation.signs 26 0xb1939783b39887a14391981091749783817387a19731981091749783817387a1984084a78173807387a18471817387a175a1a471)) = box27686_15_gram630_run0 := by decide +kernel

private theorem box27686_15_gram630_run : box27686_15_gram629_left.bind (run row27686Orientation.signs 26 0xb1939783b39887a14391981091749783817387a19731981091749783817387a1984084a78173807387a18471817387a175a1a471) = box27686_15_gram630_run0 :=
  box27686_15_gram630_run0_eq

private def box27686_15_gram630_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram630_run0 0 0 3 7 (27468391284405) false).map Grid.toRows)
private def box27686_15_gram630_left : Option (Grid 12) := box27686_15_gram630_leftRows.map Grid.ofRows
private theorem box27686_15_gram630_left_eq : splitChild? row27686Orientation.signs box27686_15_gram630_run0 0 0 3 7 (27468391284405) false = box27686_15_gram630_left := by decide +kernel

private def box27686_15_gram630_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram630_run0 0 0 3 7 (27468391284405) true).map Grid.toRows)
private def box27686_15_gram630_right : Option (Grid 12) := box27686_15_gram630_rightRows.map Grid.ofRows
private theorem box27686_15_gram630_right_eq : splitChild? row27686Orientation.signs box27686_15_gram630_run0 0 0 3 7 (27468391284405) true = box27686_15_gram630_right := by decide +kernel

private def box27686_15_gram631_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram630_left.bind (run row27686Orientation.signs 32 0x52b6b284b573b27382735273b75387a175a1b781b4818471537142318490213098103210b398b198b7947194b18491749783917381732173807387a1903184902130981032109174978391738173217380737032))).map Grid.toRows)
private def box27686_15_gram631_run0 : Option (Grid 12) := box27686_15_gram631_run0Rows.map Grid.ofRows
private theorem box27686_15_gram631_run0_eq : (box27686_15_gram630_left.bind (run row27686Orientation.signs 32 0x52b6b284b573b27382735273b75387a175a1b781b4818471537142318490213098103210b398b198b7947194b18491749783917381732173807387a1903184902130981032109174978391738173217380737032)) = box27686_15_gram631_run0 := by decide +kernel

private def box27686_15_gram631_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram631_run0.bind (run row27686Orientation.signs 10 0x52b6b284b573b27382735273b75387a175a1b781))).map Grid.toRows)
private def box27686_15_gram631_run32 : Option (Grid 12) := box27686_15_gram631_run32Rows.map Grid.ofRows
private theorem box27686_15_gram631_run32_eq : (box27686_15_gram631_run0.bind (run row27686Orientation.signs 10 0x52b6b284b573b27382735273b75387a175a1b781)) = box27686_15_gram631_run32 := by decide +kernel

private theorem box27686_15_gram631_run : box27686_15_gram630_left.bind (run row27686Orientation.signs 42 0x52b6b284b573b27382735273b75387a175a1b781b4818471537142318490213098103210b398b198b7947194b18491749783917381732173807387a1903184902130981032109174978391738173217380737032) = box27686_15_gram631_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x52b6b284b573b27382735273b75387a175a1b781b4818471537142318490213098103210b398b198b7947194b18491749783917381732173807387a1903184902130981032109174978391738173217380737032 box27686_15_gram631_run0_eq (box27686_15_gram631_run32_eq)

def box27686_15_gram631 : Tree 12 := .close 42 0x52b6b284b573b27382735273b75387a175a1b781b4818471537142318490213098103210b398b198b7947194b18491749783917381732173807387a1903184902130981032109174978391738173217380737032
private theorem box27686_15_gram631_checked : box27686_15_gram631.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram630_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram631_run (by decide +kernel)

private def box27686_15_gram632_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram630_right.bind (run row27686Orientation.signs 32 0xb265b284b57382735273b56287a175a1b2a18791ba81b781b48184715371a27142718741973142318490213098103210b398b198b7947194b18491748493819397839873527391732173807387a175a18791439180918471537143719731903170314031213032107194917484938193978398739173217343719731))).map Grid.toRows)
private def box27686_15_gram632_run0 : Option (Grid 12) := box27686_15_gram632_run0Rows.map Grid.ofRows
private theorem box27686_15_gram632_run0_eq : (box27686_15_gram630_right.bind (run row27686Orientation.signs 32 0xb265b284b57382735273b56287a175a1b2a18791ba81b781b48184715371a27142718741973142318490213098103210b398b198b7947194b18491748493819397839873527391732173807387a175a18791439180918471537143719731903170314031213032107194917484938193978398739173217343719731)) = box27686_15_gram632_run0 := by decide +kernel

private def box27686_15_gram632_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram632_run0.bind (run row27686Orientation.signs 30 0xb265b284b57382735273b56287a175a1b2a18791ba81b781b48184715371a27142718741973142318490213098103210b398b198b7947194b1849174))).map Grid.toRows)
private def box27686_15_gram632_run32 : Option (Grid 12) := box27686_15_gram632_run32Rows.map Grid.ofRows
private theorem box27686_15_gram632_run32_eq : (box27686_15_gram632_run0.bind (run row27686Orientation.signs 30 0xb265b284b57382735273b56287a175a1b2a18791ba81b781b48184715371a27142718741973142318490213098103210b398b198b7947194b1849174)) = box27686_15_gram632_run32 := by decide +kernel

private theorem box27686_15_gram632_run : box27686_15_gram630_right.bind (run row27686Orientation.signs 62 0xb265b284b57382735273b56287a175a1b2a18791ba81b781b48184715371a27142718741973142318490213098103210b398b198b7947194b18491748493819397839873527391732173807387a175a18791439180918471537143719731903170314031213032107194917484938193978398739173217343719731) = box27686_15_gram632_run32 :=
  run_from_eq row27686Orientation.signs 32 30 0xb265b284b57382735273b56287a175a1b2a18791ba81b781b48184715371a27142718741973142318490213098103210b398b198b7947194b18491748493819397839873527391732173807387a175a18791439180918471537143719731903170314031213032107194917484938193978398739173217343719731 box27686_15_gram632_run0_eq (box27686_15_gram632_run32_eq)

def box27686_15_gram632 : Tree 12 := .close 62 0xb265b284b57382735273b56287a175a1b2a18791ba81b781b48184715371a27142718741973142318490213098103210b398b198b7947194b18491748493819397839873527391732173807387a175a18791439180918471537143719731903170314031213032107194917484938193978398739173217343719731
private theorem box27686_15_gram632_checked : box27686_15_gram632.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram630_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram632_run (by decide +kernel)

def box27686_15_gram630 : Tree 12 := .split 26 0xb1939783b39887a14391981091749783817387a19731981091749783817387a1984084a78173807387a18471817387a175a1a471 3 7 (27468391284405) box27686_15_gram631 box27686_15_gram632
private theorem box27686_15_gram630_checked : box27686_15_gram630.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram629_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram630_run box27686_15_gram630_left_eq box27686_15_gram630_right_eq box27686_15_gram631_checked box27686_15_gram632_checked

private def box27686_15_gram633_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram629_right.bind (run row27686Orientation.signs 6 0x847143a787a375a1a471a371))).map Grid.toRows)
private def box27686_15_gram633_run0 : Option (Grid 12) := box27686_15_gram633_run0Rows.map Grid.ofRows
private theorem box27686_15_gram633_run0_eq : (box27686_15_gram629_right.bind (run row27686Orientation.signs 6 0x847143a787a375a1a471a371)) = box27686_15_gram633_run0 := by decide +kernel

private theorem box27686_15_gram633_run : box27686_15_gram629_right.bind (run row27686Orientation.signs 6 0x847143a787a375a1a471a371) = box27686_15_gram633_run0 :=
  box27686_15_gram633_run0_eq

private def box27686_15_gram633_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram633_run0 0 0 3 7 (27468391284405) false).map Grid.toRows)
private def box27686_15_gram633_left : Option (Grid 12) := box27686_15_gram633_leftRows.map Grid.ofRows
private theorem box27686_15_gram633_left_eq : splitChild? row27686Orientation.signs box27686_15_gram633_run0 0 0 3 7 (27468391284405) false = box27686_15_gram633_left := by decide +kernel

private def box27686_15_gram633_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram633_run0 0 0 3 7 (27468391284405) true).map Grid.toRows)
private def box27686_15_gram633_right : Option (Grid 12) := box27686_15_gram633_rightRows.map Grid.ofRows
private theorem box27686_15_gram633_right_eq : splitChild? row27686Orientation.signs box27686_15_gram633_run0 0 0 3 7 (27468391284405) true = box27686_15_gram633_right := by decide +kernel

private def box27686_15_gram634_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram633_left.bind (run row27686Orientation.signs 32 0x91749783843287a142312130981091749783827352739810321091749783917381732173807321309810321091749783703287a18173807387a1817387a18173217387a1984021303210849384738173217380736372703287a140319840213032108473817321738073703287a1537143717031))).map Grid.toRows)
private def box27686_15_gram634_run0 : Option (Grid 12) := box27686_15_gram634_run0Rows.map Grid.ofRows
private theorem box27686_15_gram634_run0_eq : (box27686_15_gram633_left.bind (run row27686Orientation.signs 32 0x91749783843287a142312130981091749783827352739810321091749783917381732173807321309810321091749783703287a18173807387a1817387a18173217387a1984021303210849384738173217380736372703287a140319840213032108473817321738073703287a1537143717031)) = box27686_15_gram634_run0 := by decide +kernel

private def box27686_15_gram634_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram634_run0.bind (run row27686Orientation.signs 26 0x91749783843287a142312130981091749783827352739810321091749783917381732173807321309810321091749783703287a1))).map Grid.toRows)
private def box27686_15_gram634_run32 : Option (Grid 12) := box27686_15_gram634_run32Rows.map Grid.ofRows
private theorem box27686_15_gram634_run32_eq : (box27686_15_gram634_run0.bind (run row27686Orientation.signs 26 0x91749783843287a142312130981091749783827352739810321091749783917381732173807321309810321091749783703287a1)) = box27686_15_gram634_run32 := by decide +kernel

private theorem box27686_15_gram634_run : box27686_15_gram633_left.bind (run row27686Orientation.signs 58 0x91749783843287a142312130981091749783827352739810321091749783917381732173807321309810321091749783703287a18173807387a1817387a18173217387a1984021303210849384738173217380736372703287a140319840213032108473817321738073703287a1537143717031) = box27686_15_gram634_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x91749783843287a142312130981091749783827352739810321091749783917381732173807321309810321091749783703287a18173807387a1817387a18173217387a1984021303210849384738173217380736372703287a140319840213032108473817321738073703287a1537143717031 box27686_15_gram634_run0_eq (box27686_15_gram634_run32_eq)

private def box27686_15_gram634_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram634_run32 0 0 1 7 (-56386349537031) false).map Grid.toRows)
private def box27686_15_gram634_left : Option (Grid 12) := box27686_15_gram634_leftRows.map Grid.ofRows
private theorem box27686_15_gram634_left_eq : splitChild? row27686Orientation.signs box27686_15_gram634_run32 0 0 1 7 (-56386349537031) false = box27686_15_gram634_left := by decide +kernel

private def box27686_15_gram634_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram634_run32 0 0 1 7 (-56386349537031) true).map Grid.toRows)
private def box27686_15_gram634_right : Option (Grid 12) := box27686_15_gram634_rightRows.map Grid.ofRows
private theorem box27686_15_gram634_right_eq : splitChild? row27686Orientation.signs box27686_15_gram634_run32 0 0 1 7 (-56386349537031) true = box27686_15_gram634_right := by decide +kernel

private def box27686_15_gram635_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram634_left.bind (run row27686Orientation.signs 32 0xa691a98196819671a961a6517651a6218621984086b961a996b861a5a685a97491749783987385738273917381738073a653635287a19671857184715371874197314031862161a591748493a9839783a273827352738173a6537653635287a175a19871a4718471a371537143719731))).map Grid.toRows)
private def box27686_15_gram635_run0 : Option (Grid 12) := box27686_15_gram635_run0Rows.map Grid.ofRows
private theorem box27686_15_gram635_run0_eq : (box27686_15_gram634_left.bind (run row27686Orientation.signs 32 0xa691a98196819671a961a6517651a6218621984086b961a996b861a5a685a97491749783987385738273917381738073a653635287a19671857184715371874197314031862161a591748493a9839783a273827352738173a6537653635287a175a19871a4718471a371537143719731)) = box27686_15_gram635_run0 := by decide +kernel

private def box27686_15_gram635_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram635_run0.bind (run row27686Orientation.signs 24 0xa691a98196819671a961a6517651a6218621984086b961a996b861a5a685a97491749783987385738273917381738073))).map Grid.toRows)
private def box27686_15_gram635_run32 : Option (Grid 12) := box27686_15_gram635_run32Rows.map Grid.ofRows
private theorem box27686_15_gram635_run32_eq : (box27686_15_gram635_run0.bind (run row27686Orientation.signs 24 0xa691a98196819671a961a6517651a6218621984086b961a996b861a5a685a97491749783987385738273917381738073)) = box27686_15_gram635_run32 := by decide +kernel

private theorem box27686_15_gram635_run : box27686_15_gram634_left.bind (run row27686Orientation.signs 56 0xa691a98196819671a961a6517651a6218621984086b961a996b861a5a685a97491749783987385738273917381738073a653635287a19671857184715371874197314031862161a591748493a9839783a273827352738173a6537653635287a175a19871a4718471a371537143719731) = box27686_15_gram635_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0xa691a98196819671a961a6517651a6218621984086b961a996b861a5a685a97491749783987385738273917381738073a653635287a19671857184715371874197314031862161a591748493a9839783a273827352738173a6537653635287a175a19871a4718471a371537143719731 box27686_15_gram635_run0_eq (box27686_15_gram635_run32_eq)

def box27686_15_gram635 : Tree 12 := .close 56 0xa691a98196819671a961a6517651a6218621984086b961a996b861a5a685a97491749783987385738273917381738073a653635287a19671857184715371874197314031862161a591748493a9839783a273827352738173a6537653635287a175a19871a4718471a371537143719731
private theorem box27686_15_gram635_checked : box27686_15_gram635.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram634_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram635_run (by decide +kernel)

private def box27686_15_gram636_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram634_right.bind (run row27686Orientation.signs 32 0x326563946493527364926352967176212130321063b996b8b39864a561a5a68592749174978385735273217387a18571547153714231a621862198402130321061a58493a27381732173a6537653635287a175a1a4718471a37153714371))).map Grid.toRows)
private def box27686_15_gram636_run0 : Option (Grid 12) := box27686_15_gram636_run0Rows.map Grid.ofRows
private theorem box27686_15_gram636_run0_eq : (box27686_15_gram634_right.bind (run row27686Orientation.signs 32 0x326563946493527364926352967176212130321063b996b8b39864a561a5a68592749174978385735273217387a18571547153714231a621862198402130321061a58493a27381732173a6537653635287a175a1a4718471a37153714371)) = box27686_15_gram636_run0 := by decide +kernel

private def box27686_15_gram636_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram636_run0.bind (run row27686Orientation.signs 15 0x326563946493527364926352967176212130321063b996b8b39864a561a5))).map Grid.toRows)
private def box27686_15_gram636_run32 : Option (Grid 12) := box27686_15_gram636_run32Rows.map Grid.ofRows
private theorem box27686_15_gram636_run32_eq : (box27686_15_gram636_run0.bind (run row27686Orientation.signs 15 0x326563946493527364926352967176212130321063b996b8b39864a561a5)) = box27686_15_gram636_run32 := by decide +kernel

private theorem box27686_15_gram636_run : box27686_15_gram634_right.bind (run row27686Orientation.signs 47 0x326563946493527364926352967176212130321063b996b8b39864a561a5a68592749174978385735273217387a18571547153714231a621862198402130321061a58493a27381732173a6537653635287a175a1a4718471a37153714371) = box27686_15_gram636_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x326563946493527364926352967176212130321063b996b8b39864a561a5a68592749174978385735273217387a18571547153714231a621862198402130321061a58493a27381732173a6537653635287a175a1a4718471a37153714371 box27686_15_gram636_run0_eq (box27686_15_gram636_run32_eq)

def box27686_15_gram636 : Tree 12 := .close 47 0x326563946493527364926352967176212130321063b996b8b39864a561a5a68592749174978385735273217387a18571547153714231a621862198402130321061a58493a27381732173a6537653635287a175a1a4718471a37153714371
private theorem box27686_15_gram636_checked : box27686_15_gram636.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram634_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram636_run (by decide +kernel)

def box27686_15_gram634 : Tree 12 := .split 58 0x91749783843287a142312130981091749783827352739810321091749783917381732173807321309810321091749783703287a18173807387a1817387a18173217387a1984021303210849384738173217380736372703287a140319840213032108473817321738073703287a1537143717031 1 7 (-56386349537031) box27686_15_gram635 box27686_15_gram636
private theorem box27686_15_gram634_checked : box27686_15_gram634.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram633_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram634_run box27686_15_gram634_left_eq box27686_15_gram634_right_eq box27686_15_gram635_checked box27686_15_gram636_checked

private def box27686_15_gram637_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram633_right.bind (run row27686Orientation.signs 32 0x9174978391738173217387a198402130321084939783847381732173807387a1984021303210847381732173807387a1213032108173217387a1817387a14031817387a143717031))).map Grid.toRows)
private def box27686_15_gram637_run0 : Option (Grid 12) := box27686_15_gram637_run0Rows.map Grid.ofRows
private theorem box27686_15_gram637_run0_eq : (box27686_15_gram633_right.bind (run row27686Orientation.signs 32 0x9174978391738173217387a198402130321084939783847381732173807387a1984021303210847381732173807387a1213032108173217387a1817387a14031817387a143717031)) = box27686_15_gram637_run0 := by decide +kernel

private def box27686_15_gram637_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram637_run0.bind (run row27686Orientation.signs 4 0x9174978391738173))).map Grid.toRows)
private def box27686_15_gram637_run32 : Option (Grid 12) := box27686_15_gram637_run32Rows.map Grid.ofRows
private theorem box27686_15_gram637_run32_eq : (box27686_15_gram637_run0.bind (run row27686Orientation.signs 4 0x9174978391738173)) = box27686_15_gram637_run32 := by decide +kernel

private theorem box27686_15_gram637_run : box27686_15_gram633_right.bind (run row27686Orientation.signs 36 0x9174978391738173217387a198402130321084939783847381732173807387a1984021303210847381732173807387a1213032108173217387a1817387a14031817387a143717031) = box27686_15_gram637_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x9174978391738173217387a198402130321084939783847381732173807387a1984021303210847381732173807387a1213032108173217387a1817387a14031817387a143717031 box27686_15_gram637_run0_eq (box27686_15_gram637_run32_eq)

private def box27686_15_gram637_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram637_run32 0 0 1 7 (-56386349537031) false).map Grid.toRows)
private def box27686_15_gram637_left : Option (Grid 12) := box27686_15_gram637_leftRows.map Grid.ofRows
private theorem box27686_15_gram637_left_eq : splitChild? row27686Orientation.signs box27686_15_gram637_run32 0 0 1 7 (-56386349537031) false = box27686_15_gram637_left := by decide +kernel

private def box27686_15_gram637_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram637_run32 0 0 1 7 (-56386349537031) true).map Grid.toRows)
private def box27686_15_gram637_right : Option (Grid 12) := box27686_15_gram637_rightRows.map Grid.ofRows
private theorem box27686_15_gram637_right_eq : splitChild? row27686Orientation.signs box27686_15_gram637_run32 0 0 1 7 (-56386349537031) true = box27686_15_gram637_right := by decide +kernel

private def box27686_15_gram638_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram637_left.bind (run row27686Orientation.signs 32 0x76327691967176519731321063b961a996b8b39861a5a685a9749174a983978385739173a6537653635287a185718741a34197318621984061a5978382735273817321738073a653635287a1847153718741403132109174849397838473527381732173637287a175a19871a471a37153714371973170313210))).map Grid.toRows)
private def box27686_15_gram638_run0 : Option (Grid 12) := box27686_15_gram638_run0Rows.map Grid.ofRows
private theorem box27686_15_gram638_run0_eq : (box27686_15_gram637_left.bind (run row27686Orientation.signs 32 0x76327691967176519731321063b961a996b8b39861a5a685a9749174a983978385739173a6537653635287a185718741a34197318621984061a5978382735273817321738073a653635287a1847153718741403132109174849397838473527381732173637287a175a19871a471a37153714371973170313210)) = box27686_15_gram638_run0 := by decide +kernel

private def box27686_15_gram638_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram638_run0.bind (run row27686Orientation.signs 29 0x76327691967176519731321063b961a996b8b39861a5a685a9749174a983978385739173a6537653635287a185718741a34197318621984061a5))).map Grid.toRows)
private def box27686_15_gram638_run32 : Option (Grid 12) := box27686_15_gram638_run32Rows.map Grid.ofRows
private theorem box27686_15_gram638_run32_eq : (box27686_15_gram638_run0.bind (run row27686Orientation.signs 29 0x76327691967176519731321063b961a996b8b39861a5a685a9749174a983978385739173a6537653635287a185718741a34197318621984061a5)) = box27686_15_gram638_run32 := by decide +kernel

private theorem box27686_15_gram638_run : box27686_15_gram637_left.bind (run row27686Orientation.signs 61 0x76327691967176519731321063b961a996b8b39861a5a685a9749174a983978385739173a6537653635287a185718741a34197318621984061a5978382735273817321738073a653635287a1847153718741403132109174849397838473527381732173637287a175a19871a471a37153714371973170313210) = box27686_15_gram638_run32 :=
  run_from_eq row27686Orientation.signs 32 29 0x76327691967176519731321063b961a996b8b39861a5a685a9749174a983978385739173a6537653635287a185718741a34197318621984061a5978382735273817321738073a653635287a1847153718741403132109174849397838473527381732173637287a175a19871a471a37153714371973170313210 box27686_15_gram638_run0_eq (box27686_15_gram638_run32_eq)

def box27686_15_gram638 : Tree 12 := .close 61 0x76327691967176519731321063b961a996b8b39861a5a685a9749174a983978385739173a6537653635287a185718741a34197318621984061a5978382735273817321738073a653635287a1847153718741403132109174849397838473527381732173637287a175a19871a471a37153714371973170313210
private theorem box27686_15_gram638_checked : box27686_15_gram638.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram637_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram638_run (by decide +kernel)

private def box27686_15_gram639_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram637_right.bind (run row27686Orientation.signs 32 0x639464936453967164716451762163b961a996b8b39861a5a685a974917497838573635287a19671857187419731a621862198402130321061a591749783a27382735273817321738073a6537653635287a18471547153714031213032108493a9838473527381732173637287a175a19871a471a371537143719731703121303210))).map Grid.toRows)
private def box27686_15_gram639_run0 : Option (Grid 12) := box27686_15_gram639_run0Rows.map Grid.ofRows
private theorem box27686_15_gram639_run0_eq : (box27686_15_gram637_right.bind (run row27686Orientation.signs 32 0x639464936453967164716451762163b961a996b8b39861a5a685a974917497838573635287a19671857187419731a621862198402130321061a591749783a27382735273817321738073a6537653635287a18471547153714031213032108493a9838473527381732173637287a175a19871a471a371537143719731703121303210)) = box27686_15_gram639_run0 := by decide +kernel

private def box27686_15_gram639_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram639_run0.bind (run row27686Orientation.signs 32 0x639464936453967164716451762163b961a996b8b39861a5a685a974917497838573635287a19671857187419731a621862198402130321061a591749783a2738273))).map Grid.toRows)
private def box27686_15_gram639_run32 : Option (Grid 12) := box27686_15_gram639_run32Rows.map Grid.ofRows
private theorem box27686_15_gram639_run32_eq : (box27686_15_gram639_run0.bind (run row27686Orientation.signs 32 0x639464936453967164716451762163b961a996b8b39861a5a685a974917497838573635287a19671857187419731a621862198402130321061a591749783a2738273)) = box27686_15_gram639_run32 := by decide +kernel

private def box27686_15_gram639_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram639_run32.bind (run row27686Orientation.signs 1 0x6394))).map Grid.toRows)
private def box27686_15_gram639_run64 : Option (Grid 12) := box27686_15_gram639_run64Rows.map Grid.ofRows
private theorem box27686_15_gram639_run64_eq : (box27686_15_gram639_run32.bind (run row27686Orientation.signs 1 0x6394)) = box27686_15_gram639_run64 := by decide +kernel

private theorem box27686_15_gram639_run : box27686_15_gram637_right.bind (run row27686Orientation.signs 65 0x639464936453967164716451762163b961a996b8b39861a5a685a974917497838573635287a19671857187419731a621862198402130321061a591749783a27382735273817321738073a6537653635287a18471547153714031213032108493a9838473527381732173637287a175a19871a471a371537143719731703121303210) = box27686_15_gram639_run64 :=
  run_from_eq row27686Orientation.signs 32 33 0x639464936453967164716451762163b961a996b8b39861a5a685a974917497838573635287a19671857187419731a621862198402130321061a591749783a27382735273817321738073a6537653635287a18471547153714031213032108493a9838473527381732173637287a175a19871a471a371537143719731703121303210 box27686_15_gram639_run0_eq (run_from_eq row27686Orientation.signs 32 1 0x639464936453967164716451762163b961a996b8b39861a5a685a974917497838573635287a19671857187419731a621862198402130321061a591749783a2738273 box27686_15_gram639_run32_eq (box27686_15_gram639_run64_eq))

def box27686_15_gram639 : Tree 12 := .close 65 0x639464936453967164716451762163b961a996b8b39861a5a685a974917497838573635287a19671857187419731a621862198402130321061a591749783a27382735273817321738073a6537653635287a18471547153714031213032108493a9838473527381732173637287a175a19871a471a371537143719731703121303210
private theorem box27686_15_gram639_checked : box27686_15_gram639.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram637_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram639_run (by decide +kernel)

def box27686_15_gram637 : Tree 12 := .split 36 0x9174978391738173217387a198402130321084939783847381732173807387a1984021303210847381732173807387a1213032108173217387a1817387a14031817387a143717031 1 7 (-56386349537031) box27686_15_gram638 box27686_15_gram639
private theorem box27686_15_gram637_checked : box27686_15_gram637.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram633_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram637_run box27686_15_gram637_left_eq box27686_15_gram637_right_eq box27686_15_gram638_checked box27686_15_gram639_checked

def box27686_15_gram633 : Tree 12 := .split 6 0x847143a787a375a1a471a371 3 7 (27468391284405) box27686_15_gram634 box27686_15_gram637
private theorem box27686_15_gram633_checked : box27686_15_gram633.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram629_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram633_run box27686_15_gram633_left_eq box27686_15_gram633_right_eq box27686_15_gram634_checked box27686_15_gram637_checked

def box27686_15_gram629 : Tree 12 := .split 10 0x7032213032102173213032102173321021732130 1 10 (91084123580941) box27686_15_gram630 box27686_15_gram633
private theorem box27686_15_gram629_checked : box27686_15_gram629.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram628_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram629_run box27686_15_gram629_left_eq box27686_15_gram629_right_eq box27686_15_gram630_checked box27686_15_gram633_checked

private def box27686_15_gram640_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram628_right.bind (run row27686Orientation.signs 22 0x2130321021736372213032102173213032102173213032102173213032102173537187a375a1a37143712130))).map Grid.toRows)
private def box27686_15_gram640_run0 : Option (Grid 12) := box27686_15_gram640_run0Rows.map Grid.ofRows
private theorem box27686_15_gram640_run0_eq : (box27686_15_gram628_right.bind (run row27686Orientation.signs 22 0x2130321021736372213032102173213032102173213032102173213032102173537187a375a1a37143712130)) = box27686_15_gram640_run0 := by decide +kernel

private theorem box27686_15_gram640_run : box27686_15_gram628_right.bind (run row27686Orientation.signs 22 0x2130321021736372213032102173213032102173213032102173213032102173537187a375a1a37143712130) = box27686_15_gram640_run0 :=
  box27686_15_gram640_run0_eq

private def box27686_15_gram640_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram640_run0 0 0 1 10 (91084123580941) false).map Grid.toRows)
private def box27686_15_gram640_left : Option (Grid 12) := box27686_15_gram640_leftRows.map Grid.ofRows
private theorem box27686_15_gram640_left_eq : splitChild? row27686Orientation.signs box27686_15_gram640_run0 0 0 1 10 (91084123580941) false = box27686_15_gram640_left := by decide +kernel

private def box27686_15_gram640_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram640_run0 0 0 1 10 (91084123580941) true).map Grid.toRows)
private def box27686_15_gram640_right : Option (Grid 12) := box27686_15_gram640_rightRows.map Grid.ofRows
private theorem box27686_15_gram640_right_eq : splitChild? row27686Orientation.signs box27686_15_gram640_run0 0 0 1 10 (91084123580941) true = box27686_15_gram640_right := by decide +kernel

private def box27686_15_gram641_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram640_left.bind (run row27686Orientation.signs 32 0x763276a1a671a65163876187617575637632638787a1862176216321618761a58273817387a1a621762161a581737653635287a1a6218173615287a153715273817387a175a1a271))).map Grid.toRows)
private def box27686_15_gram641_run0 : Option (Grid 12) := box27686_15_gram641_run0Rows.map Grid.ofRows
private theorem box27686_15_gram641_run0_eq : (box27686_15_gram640_left.bind (run row27686Orientation.signs 32 0x763276a1a671a65163876187617575637632638787a1862176216321618761a58273817387a1a621762161a581737653635287a1a6218173615287a153715273817387a175a1a271)) = box27686_15_gram641_run0 := by decide +kernel

private def box27686_15_gram641_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram641_run0.bind (run row27686Orientation.signs 4 0x763276a1a671a651))).map Grid.toRows)
private def box27686_15_gram641_run32 : Option (Grid 12) := box27686_15_gram641_run32Rows.map Grid.ofRows
private theorem box27686_15_gram641_run32_eq : (box27686_15_gram641_run0.bind (run row27686Orientation.signs 4 0x763276a1a671a651)) = box27686_15_gram641_run32 := by decide +kernel

private theorem box27686_15_gram641_run : box27686_15_gram640_left.bind (run row27686Orientation.signs 36 0x763276a1a671a65163876187617575637632638787a1862176216321618761a58273817387a1a621762161a581737653635287a1a6218173615287a153715273817387a175a1a271) = box27686_15_gram641_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x763276a1a671a65163876187617575637632638787a1862176216321618761a58273817387a1a621762161a581737653635287a1a6218173615287a153715273817387a175a1a271 box27686_15_gram641_run0_eq (box27686_15_gram641_run32_eq)

def box27686_15_gram641 : Tree 12 := .close 36 0x763276a1a671a65163876187617575637632638787a1862176216321618761a58273817387a1a621762161a581737653635287a1a6218173615287a153715273817387a175a1a271
private theorem box27686_15_gram641_checked : box27686_15_gram641.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram640_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram641_run (by decide +kernel)

private def box27686_15_gram642_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram640_right.bind (run row27686Orientation.signs 22 0x817387a161a5817387a1a6216175a273817387a17621817376536352615287a15273817387a175a1a471a371))).map Grid.toRows)
private def box27686_15_gram642_run0 : Option (Grid 12) := box27686_15_gram642_run0Rows.map Grid.ofRows
private theorem box27686_15_gram642_run0_eq : (box27686_15_gram640_right.bind (run row27686Orientation.signs 22 0x817387a161a5817387a1a6216175a273817387a17621817376536352615287a15273817387a175a1a471a371)) = box27686_15_gram642_run0 := by decide +kernel

private theorem box27686_15_gram642_run : box27686_15_gram640_right.bind (run row27686Orientation.signs 22 0x817387a161a5817387a1a6216175a273817387a17621817376536352615287a15273817387a175a1a471a371) = box27686_15_gram642_run0 :=
  box27686_15_gram642_run0_eq

private def box27686_15_gram642_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram642_run0 0 0 3 7 (27468391284405) false).map Grid.toRows)
private def box27686_15_gram642_left : Option (Grid 12) := box27686_15_gram642_leftRows.map Grid.ofRows
private theorem box27686_15_gram642_left_eq : splitChild? row27686Orientation.signs box27686_15_gram642_run0 0 0 3 7 (27468391284405) false = box27686_15_gram642_left := by decide +kernel

private def box27686_15_gram642_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram642_run0 0 0 3 7 (27468391284405) true).map Grid.toRows)
private def box27686_15_gram642_right : Option (Grid 12) := box27686_15_gram642_rightRows.map Grid.ofRows
private theorem box27686_15_gram642_right_eq : splitChild? row27686Orientation.signs box27686_15_gram642_run0 0 0 3 7 (27468391284405) true = box27686_15_gram642_right := by decide +kernel

private def box27686_15_gram643_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram642_left.bind (run row27686Orientation.signs 32 0x63b996b898b6b3a6ba8696a3a983a382a6818671a3718261a62176216321a940984096402130321063a864a561a5a974a27381732173a073807384a284327132703287a1a471847164715471a37182619731423170314031a6218621a02160212130321043a7a273827381732173a073713287a1a371))).map Grid.toRows)
private def box27686_15_gram643_run0 : Option (Grid 12) := box27686_15_gram643_run0Rows.map Grid.ofRows
private theorem box27686_15_gram643_run0_eq : (box27686_15_gram642_left.bind (run row27686Orientation.signs 32 0x63b996b898b6b3a6ba8696a3a983a382a6818671a3718261a62176216321a940984096402130321063a864a561a5a974a27381732173a073807384a284327132703287a1a471847164715471a37182619731423170314031a6218621a02160212130321043a7a273827381732173a073713287a1a371)) = box27686_15_gram643_run0 := by decide +kernel

private def box27686_15_gram643_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram643_run0.bind (run row27686Orientation.signs 27 0x63b996b898b6b3a6ba8696a3a983a382a6818671a3718261a62176216321a940984096402130321063a864a561a5a974a27381732173))).map Grid.toRows)
private def box27686_15_gram643_run32 : Option (Grid 12) := box27686_15_gram643_run32Rows.map Grid.ofRows
private theorem box27686_15_gram643_run32_eq : (box27686_15_gram643_run0.bind (run row27686Orientation.signs 27 0x63b996b898b6b3a6ba8696a3a983a382a6818671a3718261a62176216321a940984096402130321063a864a561a5a974a27381732173)) = box27686_15_gram643_run32 := by decide +kernel

private theorem box27686_15_gram643_run : box27686_15_gram642_left.bind (run row27686Orientation.signs 59 0x63b996b898b6b3a6ba8696a3a983a382a6818671a3718261a62176216321a940984096402130321063a864a561a5a974a27381732173a073807384a284327132703287a1a471847164715471a37182619731423170314031a6218621a02160212130321043a7a273827381732173a073713287a1a371) = box27686_15_gram643_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0x63b996b898b6b3a6ba8696a3a983a382a6818671a3718261a62176216321a940984096402130321063a864a561a5a974a27381732173a073807384a284327132703287a1a471847164715471a37182619731423170314031a6218621a02160212130321043a7a273827381732173a073713287a1a371 box27686_15_gram643_run0_eq (box27686_15_gram643_run32_eq)

def box27686_15_gram643 : Tree 12 := .close 59 0x63b996b898b6b3a6ba8696a3a983a382a6818671a3718261a62176216321a940984096402130321063a864a561a5a974a27381732173a073807384a284327132703287a1a471847164715471a37182619731423170314031a6218621a02160212130321043a7a273827381732173a073713287a1a371
private theorem box27686_15_gram643_checked : box27686_15_gram643.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram642_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram643_run (by decide +kernel)

private def box27686_15_gram644_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram642_right.bind (run row27686Orientation.signs 32 0x64316490964096b863b843a798b6b3a6617575a3a3826072763264715371826186217621a32163216021984096402130321096b863b8b3a884a7ba8661a5a2738273817321738073a382873287a164a1a6818471647182614031a6218621602198402130321084a743a7a2738273817321738073a3828732703287a18261762164212130321061a5817387a142314031a621862143a7a273827381732173a3714371))).map Grid.toRows)
private def box27686_15_gram644_run0 : Option (Grid 12) := box27686_15_gram644_run0Rows.map Grid.ofRows
private theorem box27686_15_gram644_run0_eq : (box27686_15_gram642_right.bind (run row27686Orientation.signs 32 0x64316490964096b863b843a798b6b3a6617575a3a3826072763264715371826186217621a32163216021984096402130321096b863b8b3a884a7ba8661a5a2738273817321738073a382873287a164a1a6818471647182614031a6218621602198402130321084a743a7a2738273817321738073a3828732703287a18261762164212130321061a5817387a142314031a621862143a7a273827381732173a3714371)) = box27686_15_gram644_run0 := by decide +kernel

private def box27686_15_gram644_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram644_run0.bind (run row27686Orientation.signs 32 0x64316490964096b863b843a798b6b3a6617575a3a3826072763264715371826186217621a32163216021984096402130321096b863b8b3a884a7ba8661a5a2738273817321738073a382873287a164a1a6818471647182614031a621862160219840))).map Grid.toRows)
private def box27686_15_gram644_run32 : Option (Grid 12) := box27686_15_gram644_run32Rows.map Grid.ofRows
private theorem box27686_15_gram644_run32_eq : (box27686_15_gram644_run0.bind (run row27686Orientation.signs 32 0x64316490964096b863b843a798b6b3a6617575a3a3826072763264715371826186217621a32163216021984096402130321096b863b8b3a884a7ba8661a5a2738273817321738073a382873287a164a1a6818471647182614031a621862160219840)) = box27686_15_gram644_run32 := by decide +kernel

private def box27686_15_gram644_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram644_run32.bind (run row27686Orientation.signs 17 0x64316490964096b863b843a798b6b3a6617575a3a382607276326471537182618621))).map Grid.toRows)
private def box27686_15_gram644_run64 : Option (Grid 12) := box27686_15_gram644_run64Rows.map Grid.ofRows
private theorem box27686_15_gram644_run64_eq : (box27686_15_gram644_run32.bind (run row27686Orientation.signs 17 0x64316490964096b863b843a798b6b3a6617575a3a382607276326471537182618621)) = box27686_15_gram644_run64 := by decide +kernel

private theorem box27686_15_gram644_run : box27686_15_gram642_right.bind (run row27686Orientation.signs 81 0x64316490964096b863b843a798b6b3a6617575a3a3826072763264715371826186217621a32163216021984096402130321096b863b8b3a884a7ba8661a5a2738273817321738073a382873287a164a1a6818471647182614031a6218621602198402130321084a743a7a2738273817321738073a3828732703287a18261762164212130321061a5817387a142314031a621862143a7a273827381732173a3714371) = box27686_15_gram644_run64 :=
  run_from_eq row27686Orientation.signs 32 49 0x64316490964096b863b843a798b6b3a6617575a3a3826072763264715371826186217621a32163216021984096402130321096b863b8b3a884a7ba8661a5a2738273817321738073a382873287a164a1a6818471647182614031a6218621602198402130321084a743a7a2738273817321738073a3828732703287a18261762164212130321061a5817387a142314031a621862143a7a273827381732173a3714371 box27686_15_gram644_run0_eq (run_from_eq row27686Orientation.signs 32 17 0x64316490964096b863b843a798b6b3a6617575a3a3826072763264715371826186217621a32163216021984096402130321096b863b8b3a884a7ba8661a5a2738273817321738073a382873287a164a1a6818471647182614031a621862160219840 box27686_15_gram644_run32_eq (box27686_15_gram644_run64_eq))

def box27686_15_gram644 : Tree 12 := .close 81 0x64316490964096b863b843a798b6b3a6617575a3a3826072763264715371826186217621a32163216021984096402130321096b863b8b3a884a7ba8661a5a2738273817321738073a382873287a164a1a6818471647182614031a6218621602198402130321084a743a7a2738273817321738073a3828732703287a18261762164212130321061a5817387a142314031a621862143a7a273827381732173a3714371
private theorem box27686_15_gram644_checked : box27686_15_gram644.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram642_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram644_run (by decide +kernel)

def box27686_15_gram642 : Tree 12 := .split 22 0x817387a161a5817387a1a6216175a273817387a17621817376536352615287a15273817387a175a1a471a371 3 7 (27468391284405) box27686_15_gram643 box27686_15_gram644
private theorem box27686_15_gram642_checked : box27686_15_gram642.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram640_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram642_run box27686_15_gram642_left_eq box27686_15_gram642_right_eq box27686_15_gram643_checked box27686_15_gram644_checked

def box27686_15_gram640 : Tree 12 := .split 22 0x2130321021736372213032102173213032102173213032102173213032102173537187a375a1a37143712130 1 10 (91084123580941) box27686_15_gram641 box27686_15_gram642
private theorem box27686_15_gram640_checked : box27686_15_gram640.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram628_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram640_run box27686_15_gram640_left_eq box27686_15_gram640_right_eq box27686_15_gram641_checked box27686_15_gram642_checked

def box27686_15_gram628 : Tree 12 := .split 4 0xa2733270a3717031 1 7 (-44820424855727) box27686_15_gram629 box27686_15_gram640
theorem box27686_15_gram628_checked : box27686_15_gram628.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram627_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram628_run box27686_15_gram628_left_eq box27686_15_gram628_right_eq box27686_15_gram629_checked box27686_15_gram640_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
