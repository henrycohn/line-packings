module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box31.Bounds

/-! # Gram checks for row 27686 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_31_gram2227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2203_right.bind (run row27686Orientation.signs 15 0x632032106021213032102130321021303210823021308073a37132717031))).map Grid.toRows)
private def box27686_31_gram2227_run0 : Option (Grid 12) := box27686_31_gram2227_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2227_run0_eq : (box27686_31_gram2203_right.bind (run row27686Orientation.signs 15 0x632032106021213032102130321021303210823021308073a37132717031)) = box27686_31_gram2227_run0 := by decide +kernel

private theorem box27686_31_gram2227_run : box27686_31_gram2203_right.bind (run row27686Orientation.signs 15 0x632032106021213032102130321021303210823021308073a37132717031) = box27686_31_gram2227_run0 :=
  box27686_31_gram2227_run0_eq

private def box27686_31_gram2227_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2227_run0 0 0 1 10 (108857933793623) false).map Grid.toRows)
private def box27686_31_gram2227_left : Option (Grid 12) := box27686_31_gram2227_leftRows.map Grid.ofRows
private theorem box27686_31_gram2227_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2227_run0 0 0 1 10 (108857933793623) false = box27686_31_gram2227_left := by decide +kernel

private def box27686_31_gram2227_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2227_run0 0 0 1 10 (108857933793623) true).map Grid.toRows)
private def box27686_31_gram2227_right : Option (Grid 12) := box27686_31_gram2227_rightRows.map Grid.ofRows
private theorem box27686_31_gram2227_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2227_run0 0 0 1 10 (108857933793623) true = box27686_31_gram2227_right := by decide +kernel

private def box27686_31_gram2228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2227_left.bind (run row27686Orientation.signs 9 0x87a282a1a94182a0a07375a1a471a271a051))).map Grid.toRows)
private def box27686_31_gram2228_run0 : Option (Grid 12) := box27686_31_gram2228_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2228_run0_eq : (box27686_31_gram2227_left.bind (run row27686Orientation.signs 9 0x87a282a1a94182a0a07375a1a471a271a051)) = box27686_31_gram2228_run0 := by decide +kernel

private theorem box27686_31_gram2228_run : box27686_31_gram2227_left.bind (run row27686Orientation.signs 9 0x87a282a1a94182a0a07375a1a471a271a051) = box27686_31_gram2228_run0 :=
  box27686_31_gram2228_run0_eq

private def box27686_31_gram2228_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2228_run0 0 0 1 7 (-63048999460579) false).map Grid.toRows)
private def box27686_31_gram2228_left : Option (Grid 12) := box27686_31_gram2228_leftRows.map Grid.ofRows
private theorem box27686_31_gram2228_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2228_run0 0 0 1 7 (-63048999460579) false = box27686_31_gram2228_left := by decide +kernel

private def box27686_31_gram2228_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2228_run0 0 0 1 7 (-63048999460579) true).map Grid.toRows)
private def box27686_31_gram2228_right : Option (Grid 12) := box27686_31_gram2228_rightRows.map Grid.ofRows
private theorem box27686_31_gram2228_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2228_run0 0 0 1 7 (-63048999460579) true = box27686_31_gram2228_right := by decide +kernel

private def box27686_31_gram2229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2228_left.bind (run row27686Orientation.signs 32 0x409898b696759783908380739753984387a14081957143518621762184a082a0849095402130321096b86175978386738173a073807398437632613287a154715371a271a3514351405195415431503198a084a0a980a940984082302130632084a79173a0738073607387a26372763275a182a1a4715471a371637153714371a271327176517051873175317031))).map Grid.toRows)
private def box27686_31_gram2229_run0 : Option (Grid 12) := box27686_31_gram2229_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2229_run0_eq : (box27686_31_gram2228_left.bind (run row27686Orientation.signs 32 0x409898b696759783908380739753984387a14081957143518621762184a082a0849095402130321096b86175978386738173a073807398437632613287a154715371a271a3514351405195415431503198a084a0a980a940984082302130632084a79173a0738073607387a26372763275a182a1a4715471a371637153714371a271327176517051873175317031)) = box27686_31_gram2229_run0 := by decide +kernel

private def box27686_31_gram2229_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2229_run0.bind (run row27686Orientation.signs 32 0x409898b696759783908380739753984387a14081957143518621762184a082a0849095402130321096b86175978386738173a073807398437632613287a154715371a271a3514351405195415431))).map Grid.toRows)
private def box27686_31_gram2229_run32 : Option (Grid 12) := box27686_31_gram2229_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2229_run32_eq : (box27686_31_gram2229_run0.bind (run row27686Orientation.signs 32 0x409898b696759783908380739753984387a14081957143518621762184a082a0849095402130321096b86175978386738173a073807398437632613287a154715371a271a3514351405195415431)) = box27686_31_gram2229_run32 := by decide +kernel

private def box27686_31_gram2229_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2229_run32.bind (run row27686Orientation.signs 7 0x409898b696759783908380739753))).map Grid.toRows)
private def box27686_31_gram2229_run64 : Option (Grid 12) := box27686_31_gram2229_run64Rows.map Grid.ofRows
private theorem box27686_31_gram2229_run64_eq : (box27686_31_gram2229_run32.bind (run row27686Orientation.signs 7 0x409898b696759783908380739753)) = box27686_31_gram2229_run64 := by decide +kernel

private theorem box27686_31_gram2229_run : box27686_31_gram2228_left.bind (run row27686Orientation.signs 71 0x409898b696759783908380739753984387a14081957143518621762184a082a0849095402130321096b86175978386738173a073807398437632613287a154715371a271a3514351405195415431503198a084a0a980a940984082302130632084a79173a0738073607387a26372763275a182a1a4715471a371637153714371a271327176517051873175317031) = box27686_31_gram2229_run64 :=
  run_from_eq row27686Orientation.signs 32 39 0x409898b696759783908380739753984387a14081957143518621762184a082a0849095402130321096b86175978386738173a073807398437632613287a154715371a271a3514351405195415431503198a084a0a980a940984082302130632084a79173a0738073607387a26372763275a182a1a4715471a371637153714371a271327176517051873175317031 box27686_31_gram2229_run0_eq (run_from_eq row27686Orientation.signs 32 7 0x409898b696759783908380739753984387a14081957143518621762184a082a0849095402130321096b86175978386738173a073807398437632613287a154715371a271a3514351405195415431 box27686_31_gram2229_run32_eq (box27686_31_gram2229_run64_eq))

def box27686_31_gram2229 : Tree 12 := .close 71 0x409898b696759783908380739753984387a14081957143518621762184a082a0849095402130321096b86175978386738173a073807398437632613287a154715371a271a3514351405195415431503198a084a0a980a940984082302130632084a79173a0738073607387a26372763275a182a1a4715471a371637153714371a271327176517051873175317031
private theorem box27686_31_gram2229_checked : box27686_31_gram2229.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2228_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2229_run (by decide +kernel)

private def box27686_31_gram2230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2228_right.bind (run row27686Orientation.signs 7 0x5471403184a787a175a1a4714371))).map Grid.toRows)
private def box27686_31_gram2230_run0 : Option (Grid 12) := box27686_31_gram2230_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2230_run0_eq : (box27686_31_gram2228_right.bind (run row27686Orientation.signs 7 0x5471403184a787a175a1a4714371)) = box27686_31_gram2230_run0 := by decide +kernel

private theorem box27686_31_gram2230_run : box27686_31_gram2228_right.bind (run row27686Orientation.signs 7 0x5471403184a787a175a1a4714371) = box27686_31_gram2230_run0 :=
  box27686_31_gram2230_run0_eq

private def box27686_31_gram2230_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2230_run0 0 0 3 7 (110109546295297) false).map Grid.toRows)
private def box27686_31_gram2230_left : Option (Grid 12) := box27686_31_gram2230_leftRows.map Grid.ofRows
private theorem box27686_31_gram2230_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2230_run0 0 0 3 7 (110109546295297) false = box27686_31_gram2230_left := by decide +kernel

private def box27686_31_gram2230_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2230_run0 0 0 3 7 (110109546295297) true).map Grid.toRows)
private def box27686_31_gram2230_right : Option (Grid 12) := box27686_31_gram2230_rightRows.map Grid.ofRows
private theorem box27686_31_gram2230_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2230_run0 0 0 3 7 (110109546295297) true = box27686_31_gram2230_right := by decide +kernel

private def box27686_31_gram2231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2230_left.bind (run row27686Orientation.signs 32 0x826186b996b8967561759571862176219840617597838273762184a08490984061a58073a62161a5a62184a082a07653615287a152a1a271527121309541973154314031327043a78173a07380739143a371537143717031))).map Grid.toRows)
private def box27686_31_gram2231_run0 : Option (Grid 12) := box27686_31_gram2231_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2231_run0_eq : (box27686_31_gram2230_left.bind (run row27686Orientation.signs 32 0x826186b996b8967561759571862176219840617597838273762184a08490984061a58073a62161a5a62184a082a07653615287a152a1a271527121309541973154314031327043a78173a07380739143a371537143717031)) = box27686_31_gram2231_run0 := by decide +kernel

private def box27686_31_gram2231_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2231_run0.bind (run row27686Orientation.signs 12 0x826186b996b8967561759571862176219840617597838273))).map Grid.toRows)
private def box27686_31_gram2231_run32 : Option (Grid 12) := box27686_31_gram2231_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2231_run32_eq : (box27686_31_gram2231_run0.bind (run row27686Orientation.signs 12 0x826186b996b8967561759571862176219840617597838273)) = box27686_31_gram2231_run32 := by decide +kernel

private theorem box27686_31_gram2231_run : box27686_31_gram2230_left.bind (run row27686Orientation.signs 44 0x826186b996b8967561759571862176219840617597838273762184a08490984061a58073a62161a5a62184a082a07653615287a152a1a271527121309541973154314031327043a78173a07380739143a371537143717031) = box27686_31_gram2231_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x826186b996b8967561759571862176219840617597838273762184a08490984061a58073a62161a5a62184a082a07653615287a152a1a271527121309541973154314031327043a78173a07380739143a371537143717031 box27686_31_gram2231_run0_eq (box27686_31_gram2231_run32_eq)

def box27686_31_gram2231 : Tree 12 := .close 44 0x826186b996b8967561759571862176219840617597838273762184a08490984061a58073a62161a5a62184a082a07653615287a152a1a271527121309541973154314031327043a78173a07380739143a371537143717031
private theorem box27686_31_gram2231_checked : box27686_31_gram2231.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2230_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2231_run (by decide +kernel)

private def box27686_31_gram2232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2230_right.bind (run row27686Orientation.signs 32 0x8162826182a086b996b8967561759571a271954197318621762182a09840213032109783807391439043615287a152a14081a2715271543184a0849098408230213043a78173a073807376539043a371437132717031))).map Grid.toRows)
private def box27686_31_gram2232_run0 : Option (Grid 12) := box27686_31_gram2232_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2232_run0_eq : (box27686_31_gram2230_right.bind (run row27686Orientation.signs 32 0x8162826182a086b996b8967561759571a271954197318621762182a09840213032109783807391439043615287a152a14081a2715271543184a0849098408230213043a78173a073807376539043a371437132717031)) = box27686_31_gram2232_run0 := by decide +kernel

private def box27686_31_gram2232_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2232_run0.bind (run row27686Orientation.signs 11 0x8162826182a086b996b8967561759571a27195419731))).map Grid.toRows)
private def box27686_31_gram2232_run32 : Option (Grid 12) := box27686_31_gram2232_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2232_run32_eq : (box27686_31_gram2232_run0.bind (run row27686Orientation.signs 11 0x8162826182a086b996b8967561759571a27195419731)) = box27686_31_gram2232_run32 := by decide +kernel

private theorem box27686_31_gram2232_run : box27686_31_gram2230_right.bind (run row27686Orientation.signs 43 0x8162826182a086b996b8967561759571a271954197318621762182a09840213032109783807391439043615287a152a14081a2715271543184a0849098408230213043a78173a073807376539043a371437132717031) = box27686_31_gram2232_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x8162826182a086b996b8967561759571a271954197318621762182a09840213032109783807391439043615287a152a14081a2715271543184a0849098408230213043a78173a073807376539043a371437132717031 box27686_31_gram2232_run0_eq (box27686_31_gram2232_run32_eq)

def box27686_31_gram2232 : Tree 12 := .close 43 0x8162826182a086b996b8967561759571a271954197318621762182a09840213032109783807391439043615287a152a14081a2715271543184a0849098408230213043a78173a073807376539043a371437132717031
private theorem box27686_31_gram2232_checked : box27686_31_gram2232.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2230_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2232_run (by decide +kernel)

def box27686_31_gram2230 : Tree 12 := .split 7 0x5471403184a787a175a1a4714371 3 7 (110109546295297) box27686_31_gram2231 box27686_31_gram2232
private theorem box27686_31_gram2230_checked : box27686_31_gram2230.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2228_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2230_run box27686_31_gram2230_left_eq box27686_31_gram2230_right_eq box27686_31_gram2231_checked box27686_31_gram2232_checked

def box27686_31_gram2228 : Tree 12 := .split 9 0x87a282a1a94182a0a07375a1a471a271a051 1 7 (-63048999460579) box27686_31_gram2229 box27686_31_gram2230
private theorem box27686_31_gram2228_checked : box27686_31_gram2228.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2227_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2228_run box27686_31_gram2228_left_eq box27686_31_gram2228_right_eq box27686_31_gram2229_checked box27686_31_gram2230_checked

private def box27686_31_gram2233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2227_right.bind (run row27686Orientation.signs 9 0x40314351843143a775a154a1a471a371a051))).map Grid.toRows)
private def box27686_31_gram2233_run0 : Option (Grid 12) := box27686_31_gram2233_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2233_run0_eq : (box27686_31_gram2227_right.bind (run row27686Orientation.signs 9 0x40314351843143a775a154a1a471a371a051)) = box27686_31_gram2233_run0 := by decide +kernel

private theorem box27686_31_gram2233_run : box27686_31_gram2227_right.bind (run row27686Orientation.signs 9 0x40314351843143a775a154a1a471a371a051) = box27686_31_gram2233_run0 :=
  box27686_31_gram2233_run0_eq

private def box27686_31_gram2233_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2233_run0 0 0 1 7 (-63048999460579) false).map Grid.toRows)
private def box27686_31_gram2233_left : Option (Grid 12) := box27686_31_gram2233_leftRows.map Grid.ofRows
private theorem box27686_31_gram2233_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2233_run0 0 0 1 7 (-63048999460579) false = box27686_31_gram2233_left := by decide +kernel

private def box27686_31_gram2233_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2233_run0 0 0 1 7 (-63048999460579) true).map Grid.toRows)
private def box27686_31_gram2233_right : Option (Grid 12) := box27686_31_gram2233_rightRows.map Grid.ofRows
private theorem box27686_31_gram2233_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2233_run0 0 0 1 7 (-63048999460579) true = box27686_31_gram2233_right := by decide +kernel

private def box27686_31_gram2234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2233_left.bind (run row27686Orientation.signs 32 0x826182a02130321086b996b886a561a5a675967598a385939753984395438043957154715371a2714351a621762198a084a0a940213084a743a7a37561759173a07380736152763275a1a4715471a37163715371a271527132717651973175317031))).map Grid.toRows)
private def box27686_31_gram2234_run0 : Option (Grid 12) := box27686_31_gram2234_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2234_run0_eq : (box27686_31_gram2233_left.bind (run row27686Orientation.signs 32 0x826182a02130321086b996b886a561a5a675967598a385939753984395438043957154715371a2714351a621762198a084a0a940213084a743a7a37561759173a07380736152763275a1a4715471a37163715371a271527132717651973175317031)) = box27686_31_gram2234_run0 := by decide +kernel

private def box27686_31_gram2234_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2234_run0.bind (run row27686Orientation.signs 17 0x826182a02130321086b996b886a561a5a675967598a3859397539843954380439571))).map Grid.toRows)
private def box27686_31_gram2234_run32 : Option (Grid 12) := box27686_31_gram2234_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2234_run32_eq : (box27686_31_gram2234_run0.bind (run row27686Orientation.signs 17 0x826182a02130321086b996b886a561a5a675967598a3859397539843954380439571)) = box27686_31_gram2234_run32 := by decide +kernel

private theorem box27686_31_gram2234_run : box27686_31_gram2233_left.bind (run row27686Orientation.signs 49 0x826182a02130321086b996b886a561a5a675967598a385939753984395438043957154715371a2714351a621762198a084a0a940213084a743a7a37561759173a07380736152763275a1a4715471a37163715371a271527132717651973175317031) = box27686_31_gram2234_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x826182a02130321086b996b886a561a5a675967598a385939753984395438043957154715371a2714351a621762198a084a0a940213084a743a7a37561759173a07380736152763275a1a4715471a37163715371a271527132717651973175317031 box27686_31_gram2234_run0_eq (box27686_31_gram2234_run32_eq)

def box27686_31_gram2234 : Tree 12 := .close 49 0x826182a02130321086b996b886a561a5a675967598a385939753984395438043957154715371a2714351a621762198a084a0a940213084a743a7a37561759173a07380736152763275a1a4715471a37163715371a271527132717651973175317031
private theorem box27686_31_gram2234_checked : box27686_31_gram2234.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2233_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2234_run (by decide +kernel)

private def box27686_31_gram2235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2233_right.bind (run row27686Orientation.signs 32 0x409898b6804396718621762184a082a0984086b996b86175804396718621762184a082a0984061758043762184a061a590438043a62184a061a5849397537653914380434351a05195415031a62184a0849380736152547153715271403198a0a94043a787a3a073914375a152a1a471a371a271))).map Grid.toRows)
private def box27686_31_gram2235_run0 : Option (Grid 12) := box27686_31_gram2235_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2235_run0_eq : (box27686_31_gram2233_right.bind (run row27686Orientation.signs 32 0x409898b6804396718621762184a082a0984086b996b86175804396718621762184a082a0984061758043762184a061a590438043a62184a061a5849397537653914380434351a05195415031a62184a0849380736152547153715271403198a0a94043a787a3a073914375a152a1a471a371a271)) = box27686_31_gram2235_run0 := by decide +kernel

private def box27686_31_gram2235_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2235_run0.bind (run row27686Orientation.signs 26 0x409898b6804396718621762184a082a0984086b996b86175804396718621762184a082a0984061758043762184a061a590438043))).map Grid.toRows)
private def box27686_31_gram2235_run32 : Option (Grid 12) := box27686_31_gram2235_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2235_run32_eq : (box27686_31_gram2235_run0.bind (run row27686Orientation.signs 26 0x409898b6804396718621762184a082a0984086b996b86175804396718621762184a082a0984061758043762184a061a590438043)) = box27686_31_gram2235_run32 := by decide +kernel

private theorem box27686_31_gram2235_run : box27686_31_gram2233_right.bind (run row27686Orientation.signs 58 0x409898b6804396718621762184a082a0984086b996b86175804396718621762184a082a0984061758043762184a061a590438043a62184a061a5849397537653914380434351a05195415031a62184a0849380736152547153715271403198a0a94043a787a3a073914375a152a1a471a371a271) = box27686_31_gram2235_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x409898b6804396718621762184a082a0984086b996b86175804396718621762184a082a0984061758043762184a061a590438043a62184a061a5849397537653914380434351a05195415031a62184a0849380736152547153715271403198a0a94043a787a3a073914375a152a1a471a371a271 box27686_31_gram2235_run0_eq (box27686_31_gram2235_run32_eq)

def box27686_31_gram2235 : Tree 12 := .close 58 0x409898b6804396718621762184a082a0984086b996b86175804396718621762184a082a0984061758043762184a061a590438043a62184a061a5849397537653914380434351a05195415031a62184a0849380736152547153715271403198a0a94043a787a3a073914375a152a1a471a371a271
private theorem box27686_31_gram2235_checked : box27686_31_gram2235.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2233_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2235_run (by decide +kernel)

def box27686_31_gram2233 : Tree 12 := .split 9 0x40314351843143a775a154a1a471a371a051 1 7 (-63048999460579) box27686_31_gram2234 box27686_31_gram2235
private theorem box27686_31_gram2233_checked : box27686_31_gram2233.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2227_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2233_run box27686_31_gram2233_left_eq box27686_31_gram2233_right_eq box27686_31_gram2234_checked box27686_31_gram2235_checked

def box27686_31_gram2227 : Tree 12 := .split 15 0x632032106021213032102130321021303210823021308073a37132717031 1 10 (108857933793623) box27686_31_gram2228 box27686_31_gram2233
theorem box27686_31_gram2227_checked : box27686_31_gram2227.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2203_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2227_run box27686_31_gram2227_left_eq box27686_31_gram2227_right_eq box27686_31_gram2228_checked box27686_31_gram2233_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
