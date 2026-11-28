module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Ordered-face Gram exclusions for 12 lines

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12Faces
open Census Census.PackedDisk RankThreeGram

def case16424 : FaceCase 12 Order12.bounds tab12 where
  index := 16424
  code := ⟨"12 bcd,ade,afgh,ahijb,bjkf,ceg,cfklh,cgd,dKL,dLe,eIg,gIJ",12,0x284000844000140004041410411004145,[0x4520405,0x338804,0x8c03,0x1c613,0x34aca15,0x2bce14,0x448c24,0x3cd234,0x31443,0x39843,0x2da53,0x35e53,0x85533b31c68,0x95e064,0x7b6f2452278,0x8da674,0x532884,0xab5694,0xb468c4,0xac2ed4]⟩
  orientation := .unsigned
  cuts := [.sector ⟨6, [14, 16, 18, 2, 0], 2⟩,
    .sector ⟨6, [14, 16, 18, 2, 0], 3⟩,
    .sector ⟨6, [16, 18, 2, 0, 14], 1⟩,
    .sector ⟨6, [16, 18, 2, 0, 14], 2⟩,
    .sector ⟨6, [18, 2, 0, 14, 16], 1⟩,
    .sector ⟨8, [2, 18, 20, 10], 2⟩,
    .sector ⟨8, [18, 20, 10, 2], 1⟩,
    .sector ⟨12, [20, 22, 14, 4, 10], 2⟩,
    .sector ⟨16, [6, 21, 23], 1⟩]
  tree := .box (.close 4 0xa973a791a981a971)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case16427 : FaceCase 12 Order12.bounds tab12 where
  index := 16427
  code := ⟨"12 bcd,ade,afgh,ahijb,bjkf,ceg,cflh,cgid,dhK,dLe,eLI,gJK",12,0xa04000804000140404041410411004145,[0x4520405,0x338804,0x8c03,0x1c613,0x34aca15,0x2bce14,0x448c24,0x3cd234,0x31443,0x39843,0x2da53,0x35e53,0x41c63,0x95dab4d6068,0x3e273,0x8d10a65a678,0xa5e484,0x9daa94,0xe856cc5,0x17a45ed5]⟩
  orientation := .unsigned
  cuts := [.sector ⟨4, [0, 10, 12, 14], 1⟩,
    .sector ⟨4, [0, 10, 12, 14], 2⟩,
    .sector ⟨6, [0, 14, 16, 18, 2], 1⟩,
    .sector ⟨6, [0, 14, 16, 18, 2], 3⟩,
    .sector ⟨6, [14, 16, 18, 2, 0], 2⟩,
    .sector ⟨8, [18, 20, 10, 2], 2⟩,
    .fan ⟨12,14,4,10⟩]
  tree := .box (.close 3 0x509750767095)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case16428 : FaceCase 12 Order12.bounds tab12 where
  index := 16428
  code := ⟨"12 bcd,ade,afgh,ahijb,bjkf,cekg,cfI,cld,dlG,dke,ejLf,hKi",12,0x850001014000140204001410411004145,[0x4520405,0x338804,0x8c03,0x1c613,0x34aca15,0x2bce14,0x448c24,0x3cd234,0x31443,0x75ab33c5848,0x2da53,0x6c0d2a5de58,0x859c64,0x7de274,0x52483,0x2a883,0x55693,0x4ea93,0xc8de8a5,0x15b41ab5]⟩
  orientation := .unsigned
  cuts := [.sector ⟨4, [10, 12, 14, 0], 2⟩,
    .sector ⟨6, [14, 16, 18, 2, 0], 2⟩,
    .sector ⟨6, [14, 16, 18, 2, 0], 3⟩,
    .sector ⟨6, [18, 2, 0, 14, 16], 1⟩,
    .sector ⟨8, [2, 18, 20, 10], 2⟩,
    .sector ⟨8, [2, 18, 20, 10], 3⟩,
    .fan ⟨20,10,8,18⟩]
  tree := .box (.close 3 0x975151a95197)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case16430 : FaceCase 12 Order12.bounds tab12 where
  index := 16430
  code := ⟨"12 bcd,ade,afgh,ahijb,bjkf,cekg,cfkI,cld,dlG,dke,ejLgf,hKi",12,0x850001054000140204001410411004145,[0x4520405,0x338804,0x8c03,0x1c613,0x34aca15,0x2bce14,0x448c24,0x3cd234,0x31443,0x75ab33c5848,0x2da53,0x6c0d2a5de58,0x859c64,0x7de274,0x52483,0x2a883,0x55693,0x4ea93,0x328a3,0x55ab3,0x8de8c4,0xada0d4]⟩
  orientation := .unsigned
  cuts := [.sector ⟨4, [0, 10, 12, 14], 2⟩,
    .sector ⟨4, [12, 14, 0, 10], 1⟩,
    .sector ⟨6, [0, 14, 16, 18, 2], 1⟩,
    .sector ⟨6, [0, 14, 16, 18, 2], 3⟩,
    .sector ⟨6, [14, 16, 18, 2, 0], 2⟩,
    .sector ⟨16, [6, 22, 13], 2⟩,
    .sector ⟨18, [6, 20, 8], 1⟩,
    .sector ⟨20, [18, 23, 12, 10, 8], 2⟩,
    .sector ⟨22, [14, 21, 16], 1⟩]
  tree := .box (.close 2 0xa7637690)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case16431 : FaceCase 12 Order12.bounds tab12 where
  index := 16431
  code := ⟨"12 bcd,ade,afgh,ahijb,bjkf,cekg,cfkI,cld,dlGj,die,eLgf,hKi",12,0x850000054010140204001410411004145,[0x4520405,0x338804,0x8c03,0x1c613,0x34aca15,0x2bce14,0x448c24,0x3cd234,0x31443,0x75aa99c5848,0x2da53,0x6c248a5de58,0x859c64,0x4a063,0x7de274,0x46673,0x2a883,0x55693,0x328a3,0x55ab3,0x8de8c4,0xada0d4]⟩
  orientation := .unsigned
  cuts := [.sector ⟨4, [10, 12, 14, 0], 2⟩,
    .sector ⟨6, [14, 16, 18, 2, 0], 2⟩,
    .sector ⟨8, [18, 20, 10, 2], 2⟩,
    .sector ⟨16, [22, 13, 18, 6], 2⟩,
    .sector ⟨20, [23, 12, 10, 8], 2⟩]
  tree := .box (.close 1 0xb975)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case16452 : FaceCase 12 Order12.bounds tab12 where
  index := 16452
  code := ⟨"12 bcd,ade,afgh,ahijb,bjkf,cel,clJ,cKid,dhLj,diGe,eHl,fkIg",12,0x485000204012140404001400411004145,[0x4520405,0x338804,0x8c03,0x1c613,0x34aca15,0x2bce14,0x448c24,0x3cd234,0x659444,0x1d54cd846,0x5dda54,0x1b2451e56,0x41c63,0x4a063,0x3e273,0x46673,0x55a884,0xadd694,0x9c6cc4,0xbc24d4,0x85eae4,0xa5a2f4]⟩
  orientation := .unsigned
  cuts := [.sector ⟨6, [0, 14, 16, 18, 2], 2⟩,
    .sector ⟨6, [16, 18, 2, 0, 14], 2⟩,
    .sector ⟨8, [2, 18, 20, 10], 2⟩,
    .sector ⟨10, [4, 8, 22], 1⟩,
    .sector ⟨14, [4, 21, 16, 6], 1⟩,
    .sector ⟨14, [4, 21, 16, 6], 2⟩,
    .sector ⟨14, [21, 16, 6, 4], 1⟩,
    .sector ⟨18, [16, 13, 8, 6], 2⟩]
  tree := .box (.close 4 0x42a1a28142812180)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case16534 : FaceCase 12 Order12.bounds tab12 where
  index := 16534
  code := ⟨"12 bcd,ade,afgh,ahijb,bjklf,celg,cflI,cKd,dGj,die,eHl,ekgf",12,0x405400204010140204001410411004145,[0x4520405,0x338804,0x8c03,0x1c613,0x34aca15,0x2bce14,0x448c24,0x3cd234,0x31443,0x3aa99c5847,0x2da53,0x3612451e57,0x20dbd5c66,0x4a063,0x1f4b32276,0x46673,0x5a883,0x2ac83,0x5d693,0x56e93,0x32ca3,0x5dab3]⟩
  orientation := .unsigned
  cuts := [.sector ⟨4, [10, 12, 14, 0], 2⟩,
    .sector ⟨4, [12, 14, 0, 10], 1⟩,
    .sector ⟨6, [14, 16, 18, 2, 0], 1⟩,
    .sector ⟨6, [16, 18, 2, 0, 14], 2⟩,
    .sector ⟨8, [2, 18, 20, 22, 10], 2⟩,
    .sector ⟨8, [2, 18, 20, 22, 10], 4⟩,
    .sector ⟨12, [10, 22, 17, 4], 2⟩,
    .sector ⟨18, [16, 8, 6], 1⟩,
    .sector ⟨20, [8, 15, 22], 1⟩,
    .fan ⟨22,12,10,8⟩,
    .fan ⟨22,10,8,20⟩]
  tree := .box (.close 4 0xa185a8758764a854)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case16926 : FaceCase 12 Order12.bounds tab12 where
  index := 16926
  code := ⟨"12 bcd,ade,afgh,aijb,bFkl,cJEKg,cfKh,cgi,dhLj,diF,eFGl,ekI",12,0x4804000a4010840404040410421004145,[0x22a71b20408,0x6838805,0x8c03,0x1c613,0x1a6f092ca18,0x57c4e15,0x85c8c25,0x79a9235,0x31443,0x39843,0x2da53,0x35e53,0x4a063,0x46673,0x51683,0x5a883,0x2aa93,0x56e93,0x32aa3,0x51ab3,0xe85eac5,0x14b45ed5]⟩
  orientation := .unsigned
  cuts := [.sector ⟨10, [4, 19, 9, 21, 12], 2⟩,
    .sector ⟨10, [19, 9, 21, 12, 4], 1⟩,
    .sector ⟨16, [14, 23, 18, 6], 2⟩,
    .sector ⟨22, [8, 20, 17], 2⟩,
    .fan ⟨12,14,4,10⟩,
    .fan ⟨20,8,11,13⟩]
  tree := .box (.close 3 0x978474627452)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case17221 : FaceCase 12 Order12.bounds tab12 where
  index := 17221
  code := ⟨"12 bcd,ade,afgh,aijb,bjGHk,cIlg,cfEh,cgEK,dKFL,dLe,eHI,fIJ",12,0x281000a04000140084048418401004145,[0x1151a20407,0xd0ab8806,0x8c03,0x1c613,0xd3582ca17,0xafa44e16,0x448c24,0x3cd234,0x31443,0x39843,0x2da53,0x35e53,0x95e064,0x8da674,0x3da83,0x51e83,0xd5de485,0x13b29895,0x31c93,0x3aa93,0x5a2a3,0x42eb3]⟩
  orientation := .unsigned
  cuts := [.sector ⟨0, [2, 4, 6], 1⟩,
    .sector ⟨2, [0, 6, 8], 2⟩,
    .sector ⟨4, [0, 10, 12, 14], 2⟩,
    .sector ⟨6, [0, 16, 18, 2], 1⟩,
    .sector ⟨6, [0, 16, 18, 2], 2⟩,
    .sector ⟨6, [16, 18, 2, 0], 2⟩,
    .sector ⟨8, [2, 18, 13, 15, 20], 2⟩,
    .sector ⟨8, [2, 18, 13, 15, 20], 3⟩,
    .sector ⟨8, [2, 18, 13, 15, 20], 4⟩,
    .sector ⟨8, [18, 13, 15, 20, 2], 1⟩,
    .sector ⟨8, [18, 13, 15, 20, 2], 3⟩,
    .sector ⟨10, [4, 17, 22, 12], 1⟩,
    .sector ⟨10, [17, 22, 12, 4], 2⟩,
    .sector ⟨14, [4, 12, 9, 21], 3⟩,
    .sector ⟨20, [8, 15, 17], 2⟩,
    .sector ⟨20, [15, 17, 8], 1⟩,
    .fan ⟨14,4,12,9⟩,
    .fan ⟨14,12,9,21⟩]
  tree := .box (.close 7 0x90a6a086a08280428271a0618061)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case17680 : FaceCase 12 Order12.bounds tab12 where
  index := 17680
  code := ⟨"12 bcd,ade,afgh,aijkb,bkGHl,cIJg,cfEh,cgEL,dLFj,diFk,dje,eHI",12,0xa0401005010840084048418401004145,[0x1151b20407,0xd0bb8806,0x8c03,0x1c613,0xd3782ca17,0xafb44e16,0x450c24,0x3d5234,0x31443,0x39843,0x2da53,0x35e53,0x4a063,0x52463,0x46673,0x4ea73,0x3da83,0x59e83,0xd5ca885,0x159a9895,0x31c93,0x3ae93,0x4e2a3,0x424b3]⟩
  orientation := .unsigned
  cuts := [.sector ⟨2, [0, 6, 8], 2⟩,
    .sector ⟨4, [0, 10, 12, 14], 1⟩,
    .sector ⟨4, [0, 10, 12, 14], 2⟩,
    .sector ⟨6, [0, 16, 18, 20, 2], 1⟩,
    .sector ⟨6, [0, 16, 18, 20, 2], 3⟩,
    .sector ⟨10, [4, 17, 19, 12], 1⟩,
    .sector ⟨10, [17, 19, 12, 4], 2⟩,
    .sector ⟨12, [10, 9, 14, 4], 1⟩,
    .sector ⟨18, [11, 20, 6, 16], 1⟩,
    .sector ⟨22, [8, 15, 17], 2⟩,
    .fan ⟨12,14,4,10⟩,
    .fan ⟨14,4,12,9⟩,
    .fan ⟨18,6,16,11⟩,
    .fan ⟨18,20,6,16⟩]
  tree := .box (.close 6 0xa054a5835083408254728260)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case17701 : FaceCase 12 Order12.bounds tab12 where
  index := 17701
  code := ⟨"12 bcd,ade,afghi,aijb,bjklf,celg,cflh,cgJ,cKd,dHe,eIl,ekgf",12,0x405400804008140005040410411004145,[0x4520405,0x340804,0x8c03,0x1c613,0x34aca15,0x2c4e14,0x448c24,0x3cd234,0x31443,0x39843,0x2154cdc46,0x2da53,0x35e53,0x1f2452256,0x49edbd6067,0x469663a677,0x5a883,0x2ac83,0x5d693,0x56e93,0x32ca3,0x5dab3]⟩
  orientation := .unsigned
  cuts := [.sector ⟨8, [18, 20, 22, 10, 2], 2⟩,
    .sector ⟨8, [18, 20, 22, 10, 2], 3⟩,
    .sector ⟨12, [22, 14, 4, 10], 1⟩,
    .fan ⟨12,4,10,22⟩,
    .fan ⟨12,14,4,10⟩]
  tree := .box (.close 4 0xb276b795b762b752)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case17879 : FaceCase 12 Order12.bounds tab12 where
  index := 17879
  code := ⟨"12 bcd,adef,afg,aheb,bdhi,bjkc,ckl,dlJie,ehJK,fLHI,fIg,gJh",12,0x214000850028400410005000401444145,[0x228404,0xceb30806,0x8c03,0x1c613,0x1aca14,0xadbbce16,0x20c23,0x54aedac1028,0x1d233,0x4c68cb4d638,0x651444,0x5d5a54,0x21c63,0x3d273,0x41c83,0x3e293,0xa464a4,0x9c2ab4,0x426e3,0x4ece3,0x4a2f3,0x5e4f3]⟩
  orientation := .unsigned
  cuts := [.sector ⟨6, [0, 14, 8, 2], 1⟩,
    .sector ⟨8, [2, 6, 14, 16], 3⟩,
    .sector ⟨10, [2, 18, 20, 4], 1⟩,
    .sector ⟨10, [18, 20, 4, 2], 2⟩,
    .sector ⟨14, [6, 22, 19, 16, 8], 2⟩,
    .sector ⟨18, [10, 23, 15, 17], 2⟩,
    .fan ⟨6,14,8,2⟩,
    .fan ⟨6,8,2,0⟩,
    .fan ⟨14,16,8,6⟩,
    .fan ⟨16,8,14,19⟩]
  tree := .box (.close 13 0x9021219092502150918790749183817390737043905250717041)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

end LinePackings.DirectSubgraphs.Order12Faces
