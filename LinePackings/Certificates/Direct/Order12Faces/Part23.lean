module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Ordered-face Gram exclusions for 12 lines

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12Faces
open Census Census.PackedDisk RankThreeGram

def case25840 : FaceCase 12 Order12.bounds tab12 where
  index := 25840
  code := ⟨"12 bcd,adef,agh,ahieb,bdjf,bekg,cfl,clid,dhK,eLk,fjI,gJh",12,0x214001810000100404001410410444145,[0x4628405,0x338804,0x8c03,0x1c613,0x35b4a15,0x2bce14,0x20c23,0x29023,0x1d233,0x25633,0x759844,0x6dde54,0x41c63,0x44aed5d6068,0x8d14cb4d278,0x3e273,0x552484,0x9d5694,0x10acece5,0x179522f5]⟩
  orientation := .unsigned
  cuts := [.sector ⟨2, [0, 6, 8, 10], 3⟩,
    .sector ⟨6, [0, 14, 16, 8, 2], 2⟩,
    .sector ⟨6, [14, 16, 8, 2, 0], 2⟩,
    .sector ⟨6, [14, 16, 8, 2, 0], 3⟩,
    .sector ⟨6, [16, 8, 2, 0, 14], 1⟩,
    .sector ⟨6, [16, 8, 2, 0, 14], 2⟩,
    .sector ⟨8, [2, 6, 18, 10], 2⟩,
    .sector ⟨12, [4, 10, 22], 1⟩,
    .sector ⟨14, [4, 22, 16, 6], 2⟩,
    .sector ⟨20, [10, 18, 17], 2⟩,
    .sector ⟨20, [18, 17, 10], 1⟩,
    .fan ⟨6,8,2,0⟩,
    .fan ⟨8,10,2,6⟩]
  tree := .box (.close 9 0x504350828291527198417541753121808540)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case25886 : FaceCase 12 Order12.bounds tab12 where
  index := 25886
  code := ⟨"12 bcd,adef,agh,ahieb,bdjkf,beg,cfkI,cld,dGj,eiL,eLg,hJK",12,0xa10000044010100204001410410444145,[0x4628405,0x338804,0x8c03,0x1c613,0x35b4a15,0x2bce14,0x20c23,0x29023,0x1d233,0x25633,0x1d69c5846,0x1b095de56,0x20dad9c66,0x44a064,0x8cd274,0x1f7a32276,0xa5e484,0x532884,0xab5694,0x9daa94]⟩
  orientation := .unsigned
  cuts := [.sector ⟨0, [2, 4, 6], 1⟩,
    .sector ⟨6, [14, 16, 8, 2, 0], 1⟩,
    .sector ⟨6, [14, 16, 8, 2, 0], 3⟩,
    .sector ⟨6, [16, 8, 2, 0, 14], 1⟩,
    .sector ⟨6, [16, 8, 2, 0, 14], 2⟩,
    .sector ⟨8, [2, 6, 18, 20, 10], 3⟩,
    .sector ⟨12, [4, 10, 20, 17], 2⟩,
    .sector ⟨12, [4, 10, 20, 17], 3⟩,
    .sector ⟨12, [20, 17, 4, 10], 1⟩,
    .sector ⟨22, [14, 19, 21], 2⟩]
  tree := .box (.close 4 0xa87282a1a781a841)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case25888 : FaceCase 12 Order12.bounds tab12 where
  index := 25888
  code := ⟨"12 bcd,adef,agh,ahieb,bdjkf,bekg,cfkI,cld,dGj,eiL,eLgf,hJK",12,0xa10000054010100204001410410444145,[0x4628405,0x338804,0x8c03,0x1c613,0x35b4a15,0x2bce14,0x20c23,0x29023,0x1d233,0x25633,0x1d69c5846,0x1b095de56,0x20dad9c66,0x44a064,0x8cd274,0x1f7a32276,0xa5e484,0x2a883,0x55693,0x9daa94,0x328a3,0x55ab3]⟩
  orientation := .unsigned
  cuts := [.sector ⟨0, [2, 4, 6], 1⟩,
    .sector ⟨6, [14, 16, 8, 2, 0], 1⟩,
    .sector ⟨6, [14, 16, 8, 2, 0], 3⟩,
    .sector ⟨6, [16, 8, 2, 0, 14], 1⟩,
    .sector ⟨6, [16, 8, 2, 0, 14], 2⟩,
    .sector ⟨12, [4, 10, 20, 17], 2⟩,
    .sector ⟨12, [4, 10, 20, 17], 3⟩,
    .sector ⟨12, [20, 17, 4, 10], 1⟩,
    .sector ⟨22, [14, 19, 21], 2⟩,
    .fan ⟨10,2,8,20⟩]
  tree := .box (.close 4 0xa87282a1a781a841)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case25889 : FaceCase 12 Order12.bounds tab12 where
  index := 25889
  code := ⟨"12 bcd,adef,agh,ahieb,bdjkf,bekg,cfkI,cld,dlG,eLk,ejgf,hJi",12,0x250001054000100204001410410444145,[0x4628405,0x338804,0x8c03,0x1c613,0x35b4a15,0x2bce14,0x20c23,0x29023,0x1d233,0x25633,0x75a693c5848,0x6c0c895de58,0x859c64,0x7de274,0x52483,0x2a883,0x55693,0x4ea93,0x328a3,0x55ab3,0x11bca8c5,0x159da0d5]⟩
  orientation := .unsigned
  cuts := [.sector ⟨6, [16, 8, 2, 0, 14], 2⟩,
    .sector ⟨8, [2, 6, 18, 20, 10], 2⟩,
    .sector ⟨8, [6, 18, 20, 10, 2], 1⟩,
    .sector ⟨12, [10, 20, 17, 4], 2⟩,
    .sector ⟨20, [18, 12, 10, 8], 2⟩,
    .sector ⟨22, [19, 16, 14], 1⟩]
  tree := .box (.close 2 0x98519831)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case26457 : FaceCase 12 Order12.bounds tab12 where
  index := 26457
  code := ⟨"12 bcd,adef,agh,aieb,bdHf,bejkg,cfk,clIE,dJLH,fIlk,fjlg,hkjI",12,0x590001050020400804008410410444145,[0x4628405,0x3426b4b8808,0x8c03,0x1c613,0x35b4a15,0x2bd0a944e18,0x20c23,0x29023,0x1d233,0x25633,0xeb51845,0xdadde55,0x43e064,0x8b9274,0x524a3,0x328a3,0x55ab3,0x4eab3,0x46ce3,0x5e0f3,0x5e703,0x4ad13,0x52d23,0x5eb33]⟩
  orientation := .unsigned
  cuts := [.sector ⟨2, [0, 6, 8, 10], 3⟩,
    .sector ⟨4, [0, 12, 14], 2⟩,
    .sector ⟨10, [8, 18, 20, 12, 2], 1⟩,
    .sector ⟨16, [6, 19, 23, 15], 1⟩,
    .fan ⟨6,8,2,0⟩,
    .fan ⟨8,10,2,6⟩,
    .fan ⟨22,18,17,14⟩]
  tree := .box (.close 4 0x9074905490435043)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case26490 : FaceCase 12 Order12.bounds tab12 where
  index := 26490
  code := ⟨"12 bcd,adef,agh,aieb,bdHj,bjk,ckIh,cgIE,dlGH,eLf,fLg,iJK",12,0xa40000050000500a04048400400444145,[0x8ca28406,0x342d34b8808,0x8c03,0x1c613,0x6bab4a16,0x2bd12bc4e18,0x20c23,0x549024,0x1d233,0x4cd634,0x39843,0x35e53,0x43e064,0x8b9274,0xa5e4a4,0x9daab4,0x3a2c3,0x8de8c4,0x41ed3,0xada0d4]⟩
  orientation := .signed 0x1bd192154bbc00000000000000000000000000061698975a62000000000002d348935a6200000000000000001742c200000000000000001342c2490b08000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000029253c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000113281000000000000000000000028a1040000000000000000000000000000000000000000000000000000000000000000000000000000184d222668080000000000000000000000000006697080000000000000000000000000000000000000000000000000000000000000000000000044a920000000d34880000000000004d220000000000000000000000000000000001d1644000002097080000020e208000000000000000000000000000000000000000000000000000000000000000000000005268080000000000000000486808000004068080000020400800000000000000000000007308b000000000000000000000000000000000000000325c212e20800000009709338820000000000000000071002000000000000000000000018a10400000000000000000000000000000000000000000001111814046046080100000000000148120000000000000000000000000000000000508010000004184712030800000524008000000000003100244600c20801 [⟨0,2,0,2,4⟩,⟨0,7,2,10,0⟩,⟨0,14,10,20,0⟩,⟨0,17,20,12,0⟩,⟨0,10,12,4,0⟩,⟨0,1,4,0,2⟩,⟨2,6,6,2,0⟩,⟨7,5,8,18,1⟩,⟨17,16,17,12,14⟩,⟨1,13,14,9,0⟩,⟨1,9,9,19,0⟩,⟨1,15,19,22,0⟩,⟨1,19,22,16,0⟩,⟨1,12,16,6,0⟩,⟨5,3,1,7,3⟩,⟨5,11,15,5,1⟩,⟨5,4,5,1,3⟩,⟨13,8,7,9,3⟩,⟨19,18,13,16,15⟩]
  cuts := [.sector ⟨0, [2, 4, 6], 1⟩,
    .sector ⟨0, [4, 6, 2], 1⟩,
    .sector ⟨2, [0, 6, 8, 10], 3⟩,
    .sector ⟨2, [6, 8, 10, 0], 2⟩,
    .sector ⟨4, [0, 12, 14], 1⟩,
    .sector ⟨4, [0, 12, 14], 2⟩,
    .sector ⟨6, [0, 16, 8, 2], 1⟩,
    .sector ⟨6, [16, 8, 2, 0], 2⟩,
    .sector ⟨8, [2, 6, 15, 18], 2⟩,
    .sector ⟨8, [6, 15, 18, 2], 2⟩,
    .sector ⟨8, [15, 18, 2, 6], 1⟩,
    .sector ⟨10, [2, 18, 20], 2⟩,
    .sector ⟨12, [20, 17, 14, 4], 2⟩,
    .sector ⟨14, [4, 12, 17, 9], 3⟩,
    .sector ⟨14, [12, 17, 9, 4], 2⟩,
    .sector ⟨16, [6, 22, 13, 15], 1⟩,
    .sector ⟨16, [6, 22, 13, 15], 2⟩,
    .sector ⟨16, [22, 13, 15, 6], 2⟩,
    .sector ⟨18, [8, 23, 10], 1⟩,
    .sector ⟨18, [8, 23, 10], 2⟩,
    .sector ⟨20, [10, 23, 12], 1⟩,
    .sector ⟨20, [10, 23, 12], 2⟩,
    .sector ⟨22, [16, 19, 21], 1⟩,
    .sector ⟨22, [19, 21, 16], 1⟩,
    .fan ⟨6,8,2,0⟩,
    .fan ⟨14,4,12,17⟩]
  tree := .split (206743370393976) (.split (205265626766245) (.box (.close 54 0xb321b1707140214021303210b39898b7b1a7b0a7b1a5a195b1647062a061a97064704270a170714061402140a0b7b0a7a0769784b08260828062706284328032a061427061404230213032106072706221303210b687b2876187218761839143904360436072703273813240)) (.box (.close 77 0x96536382967097409640654065ba647260727062b532968152615061523142302130321061826082807260727062813280322140423021303210b39898b761872187978454636043638281326470427071402130842032102187706242707140213060436382607270628432803242103210607270626140213032106072706221303210b687b287218791439043604360727032738121303210))) (.split (208221114021707) (.split (207482242207841) (.box (.close 80 0xa451a470546065baa1b7a0b7b1a7b1a5a195b082608260727062b532b13280325261a0615041a9702130651052103210b39898b7a1b7a0b72187a076b0949784b493b08354637143614373826382b1826182708260828072607270628432b13281328032a06150616140423021303210607270622130321084b9b39898b7b687b2872187a476b174914361439043604361826072703273813240213073203210)) (.box (.close 62 0xb1a7a195b132a97071402140423021303210b39898b7a1b7a0b7b0a72187b09497849074b083b38270628032a061a051847042709740714061403210b39898b7a1b79784614360436382b182618270828072607270628432b1328032213042103210607270622130321084b9b39898b7b2872187b174914390436043))) (.split (208959985835573) (.box (.close 76 0xb1a7a1959174b132a9709740714021303210b39898b7a0b7b0a72187a07697849074b083608280727062843281328032a061974071406140423021303210a1b72187b094978461436043b3826382b182607270628432b1327140423021303210b39898b72187978460436382607270629740714021303210607270622130321084b9b2872187b17490436043618260727032738184703240)) (.box (.close 83 0xa971a9517140a1b7b1a7b1a591a5a195978491747062b132a97084709740714021303210a1b72187a0768076978460828072607270628432b1328032a0617140423021303210a1b72187614360436382b18260727062b132714021303210b39898b7218790746043b3826382607270629740714021303210648797846043638270826072706280328470213032108043607270622130321084b9b2872187b174904360436182))))
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case26576 : FaceCase 12 Order12.bounds tab12 where
  index := 26576
  code := ⟨"12 bcd,adef,agh,aieb,bdHjf,bejk,cklh,cgIE,dLH,elkf,fjlg,gkjI",12,0x584001050000500804048400410444145,[0x8ca28406,0x342f34b8808,0x8c03,0x1c613,0x6bab4a16,0x2bd12b44e18,0x20c23,0x29023,0x1d233,0x25633,0x39843,0x35e53,0x43e064,0x8b9274,0x2a483,0x4d693,0x524a3,0x4eab3,0x5a8c3,0x746cc4,0xbc1ed4,0x56ed3,0x52d23,0x5eb33]⟩
  orientation := .unsigned
  cuts := [.sector ⟨2, [0, 6, 8, 10], 2⟩,
    .sector ⟨2, [0, 6, 8, 10], 3⟩,
    .sector ⟨2, [6, 8, 10, 0], 2⟩,
    .sector ⟨4, [0, 12, 14], 1⟩,
    .sector ⟨14, [12, 17, 9, 4], 2⟩,
    .sector ⟨18, [8, 22, 20, 10], 1⟩,
    .sector ⟨18, [8, 22, 20, 10], 2⟩,
    .fan ⟨20,10,18,22⟩]
  tree := .box (.close 4 0x40b5b4a5b0645043)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case26776 : FaceCase 12 Order12.bounds tab12 where
  index := 26776
  code := ⟨"12 bcd,adef,agh,aieb,bdij,bjkGH,clKF,cFi,dhLe,ekf,fjLG,gIK",12,0x884001090000500414020420400444145,[0x232d17a8408,0x6838805,0x8c03,0x1c613,0x1add0bb4a18,0x57c4e15,0x20c23,0x549024,0x1d233,0x4cd634,0x72d844,0x6a9e54,0x22063,0x45273,0x12a5e085,0x11b56695,0x524a3,0x368a3,0x558b3,0x4eab3,0x56cc3,0x5e8d3]⟩
  orientation := .unsigned
  cuts := [.sector ⟨4, [0, 12, 14], 2⟩,
    .sector ⟨6, [0, 16, 8, 2], 2⟩,
    .sector ⟨10, [2, 18, 20, 13, 15], 4⟩,
    .sector ⟨16, [14, 23, 8, 6], 2⟩]
  tree := .box (.close 1 0x7041)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case26859 : FaceCase 12 Order12.bounds tab12 where
  index := 26859
  code := ⟨"12 bcd,adef,agh,aieb,bdij,bkl,cJKh,cgKi,dhKLe,eLG,fGHI,fIJ",12,0x281000a90002100414040400400444145,[0x1193b28407,0x6838805,0x8c03,0x1c613,0xd77934a17,0x57c4e15,0x20c23,0x1546c9026,0x1d233,0x133655636,0x39843,0x35e53,0x22063,0x45273,0x95e084,0x8da694,0xb468a4,0xac2eb4,0x3aac3,0x51ed3,0x42ae3,0x522f3]⟩
  orientation := .signed 0xa364824aa20a490800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000142a8800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015490800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006080100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000044600c00000 [⟨0,2,0,2,4⟩,⟨0,7,2,10,0⟩,⟨0,16,10,22,0⟩,⟨0,15,22,19,0⟩,⟨0,9,19,12,0⟩,⟨0,10,12,4,0⟩,⟨0,1,4,0,2⟩,⟨2,6,6,2,0⟩,⟨7,14,8,18,2⟩,⟨7,4,18,13,1⟩,⟨7,19,13,20,2⟩,⟨16,21,20,17,10⟩,⟨15,13,17,9,7⟩,⟨9,17,11,21,3⟩,⟨9,18,21,12,3⟩,⟨9,8,9,3,7⟩,⟨1,20,14,16,0⟩,⟨1,12,16,6,0⟩,⟨4,5,1,5,3⟩,⟨4,11,5,13,1⟩,⟨4,3,3,1,5⟩]
  cuts := [.sector ⟨0, [4, 6, 2], 1⟩,
    .sector ⟨2, [6, 8, 10, 0], 2⟩,
    .sector ⟨2, [8, 10, 0, 6], 1⟩,
    .sector ⟨4, [0, 12, 14], 1⟩,
    .sector ⟨6, [0, 16, 8, 2], 1⟩,
    .sector ⟨8, [6, 16, 18, 2], 2⟩,
    .sector ⟨12, [4, 19, 21, 14], 1⟩,
    .sector ⟨12, [19, 21, 14, 4], 1⟩,
    .sector ⟨12, [19, 21, 14, 4], 2⟩,
    .sector ⟨14, [4, 12, 21, 16], 3⟩,
    .sector ⟨16, [6, 14, 21, 23, 8], 2⟩,
    .sector ⟨16, [6, 14, 21, 23, 8], 3⟩,
    .sector ⟨16, [14, 21, 23, 8, 6], 2⟩,
    .sector ⟨16, [14, 21, 23, 8, 6], 3⟩,
    .sector ⟨16, [21, 23, 8, 6, 14], 1⟩,
    .sector ⟨16, [21, 23, 8, 6, 14], 2⟩,
    .sector ⟨18, [8, 23, 13], 2⟩,
    .sector ⟨18, [23, 13, 8], 1⟩,
    .sector ⟨20, [10, 13, 15, 17], 1⟩,
    .sector ⟨20, [10, 13, 15, 17], 2⟩,
    .sector ⟨22, [10, 17, 19], 2⟩,
    .fan ⟨6,16,8,2⟩,
    .fan ⟨6,8,2,0⟩,
    .fan ⟨14,4,12,21⟩,
    .fan ⟨20,13,15,17⟩]
  tree := .box (.close 28 0x635465a35463654363406430631064a9a95463546382618260823281218064a954a932a965b764a782a782a66184a974a9b354a380438041)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case26903 : FaceCase 12 Order12.bounds tab12 where
  index := 26903
  code := ⟨"12 bcd,adef,agh,aieb,bdijf,beg,cfkl,cli,dhKe,eKL,gIJ,gJh",12,0x214002840000100414000410410444145,[0x4628405,0x6838805,0x8c03,0x1c613,0x35b4a15,0x57c4e15,0x20c23,0x29023,0x1d233,0x25633,0x759844,0x6dde54,0x22063,0x45273,0x956084,0x532917de488,0x9d9d0ab5698,0x8d2694,0xb4e8c4,0xacaed4]⟩
  orientation := .unsigned
  cuts := [.sector ⟨2, [0, 6, 8, 10], 3⟩,
    .sector ⟨6, [0, 16, 8, 2], 1⟩,
    .sector ⟨8, [2, 6, 16, 18, 10], 3⟩,
    .sector ⟨8, [16, 18, 10, 2, 6], 2⟩,
    .sector ⟨8, [18, 10, 2, 6, 16], 1⟩,
    .sector ⟨12, [10, 20, 22, 4], 2⟩,
    .sector ⟨14, [22, 16, 4], 1⟩,
    .sector ⟨18, [8, 21, 23], 2⟩,
    .fan ⟨6,8,2,0⟩,
    .fan ⟨8,2,6,16⟩,
    .fan ⟨8,10,2,6⟩]
  tree := .box (.close 9 0xb085b094b854905480535081854190418041)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case26964 : FaceCase 12 Order12.bounds tab12 where
  index := 26964
  code := ⟨"12 bcd,adef,agh,aieb,bdijk,bkg,cfJh,cgli,dhe,eGL,eLf,hJK",12,0xa10000014002100414040410400444145,[0x4628405,0x6838805,0x8c03,0x1c613,0x35b4a15,0x57c4e15,0x20c23,0x551024,0x1d233,0x4d5634,0x39843,0x35e53,0x22063,0x45273,0x93575b3a088,0xa5e484,0x8bef4532698,0x9daa94,0x75a6c4,0x95ded4]⟩
  orientation := .unsigned
  cuts := [.sector ⟨4, [0, 12, 14], 1⟩,
    .sector ⟨6, [0, 16, 8, 2], 1⟩,
    .sector ⟨8, [16, 18, 20, 2, 6], 2⟩,
    .sector ⟨10, [2, 20, 12], 1⟩,
    .sector ⟨10, [2, 20, 12], 2⟩,
    .sector ⟨10, [20, 12, 2], 1⟩,
    .sector ⟨14, [12, 22, 16, 4], 2⟩,
    .sector ⟨18, [8, 13, 23], 1⟩,
    .fan ⟨6,8,2,0⟩,
    .fan ⟨8,2,6,16⟩]
  tree := .box (.close 5 0x861061a8a68461848041)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case27008 : FaceCase 12 Order12.bounds tab12 where
  index := 27008
  code := ⟨"12 bcd,adef,agh,aieb,bdijk,blg,cfKh,cgji,dhe,ehL,eLG,fJK",12,0xa01000084004100414040410400444145,[0x4628405,0x6838805,0x8c03,0x1c613,0x35b4a15,0x57c4e15,0x20c23,0x55a6f6d1028,0x1d233,0x4d58e95d638,0x39843,0x35e53,0x22063,0x45273,0x93a084,0xa5e484,0x8be694,0x9daa94,0x656ca4,0xbd1ab4]⟩
  orientation := .unsigned
  cuts := [.sector ⟨0, [4, 6, 2], 1⟩,
    .sector ⟨2, [6, 8, 10, 0], 2⟩,
    .sector ⟨8, [2, 6, 16, 18, 20], 3⟩,
    .sector ⟨8, [2, 6, 16, 18, 20], 4⟩,
    .sector ⟨8, [6, 16, 18, 20, 2], 2⟩,
    .sector ⟨8, [6, 16, 18, 20, 2], 3⟩,
    .sector ⟨8, [16, 18, 20, 2, 6], 1⟩,
    .sector ⟨10, [2, 22, 12], 2⟩,
    .sector ⟨12, [4, 10, 21, 14], 1⟩,
    .sector ⟨12, [4, 10, 21, 14], 2⟩,
    .sector ⟨14, [4, 12, 18, 16], 2⟩,
    .sector ⟨14, [12, 18, 16, 4], 1⟩,
    .sector ⟨14, [12, 18, 16, 4], 2⟩,
    .sector ⟨22, [10, 19, 21], 1⟩,
    .sector ⟨22, [10, 19, 21], 2⟩,
    .sector ⟨22, [19, 21, 10], 1⟩,
    .fan ⟨8,2,6,16⟩]
  tree := .box (.close 6 0xa95393a2a96295629681a531)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

end LinePackings.DirectSubgraphs.Order12Faces
