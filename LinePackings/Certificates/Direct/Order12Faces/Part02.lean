module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Ordered-face Gram exclusions for 12 lines

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12Faces
open Census Census.PackedDisk RankThreeGram

def case6365 : FaceCase 12 Order12.bounds tab12 where
  index := 6365
  code := ⟨"12 bcd,ade,afg,aghib,bif,ceHjk,ckd,dFJ,dle,fHLk,fjLg,iJK",12,0xa40001050008400014021001411004145,[0x4520405,0x330804,0x8c03,0x1c613,0x34aca15,0x2b4e14,0x440c24,0x3c5234,0x651444,0x5d5a54,0x72d31bd1868,0x10b4dc65,0x6d6d0429e78,0xf95e275,0x49ea3,0x524a3,0x3a6b3,0x4eab3,0x52f23,0x5ab33]⟩
  orientation := .unsigned
  cuts := [.sector ⟨6, [14, 16, 2, 0, 12], 1⟩,
    .sector ⟨10, [8, 15, 18, 20, 4], 1⟩]
  tree := .box (.close 1 0x8074)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case6404 : FaceCase 12 Order12.bounds tab12 where
  index := 6404
  code := ⟨"12 bcd,ade,afg,aghib,bij,cjH,ckd,dkF,dle,elKf,gLJh,iKj",12,0x940002140000500014021001401004145,[0x8a920406,0x330804,0x8c03,0x1c613,0x699aca16,0x2b4e14,0x440c24,0x3c5234,0x652f13bd448,0x5b8d0b55a58,0x751864,0x6d5e74,0x95a084,0x8de694,0x7d64a4,0x9d1cb4,0x56d23,0x5e933]⟩
  orientation := .signed 0x1644e900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000406608000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,12,8,18,0⟩,⟨0,14,18,10,0⟩,⟨0,8,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,9,6,16,2⟩,⟨12,16,22,18,8⟩,⟨14,11,21,15,7⟩,⟨8,7,7,17,3⟩,⟨8,13,17,23,4⟩,⟨8,17,23,20,4⟩,⟨8,10,20,12,4⟩,⟨9,5,5,13,1⟩,⟨9,15,14,11,5⟩,⟨9,4,11,5,1⟩,⟨7,3,7,3,1⟩]
  cuts := [.sector ⟨6, [0, 12, 14, 16, 2], 3⟩,
    .sector ⟨6, [12, 14, 16, 2, 0], 2⟩]
  tree := .box (.close 1 0x8063)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case6407 : FaceCase 12 Order12.bounds tab12 where
  index := 6407
  code := ⟨"12 bcd,ade,afg,aghib,bij,cjH,ckd,dkJF,dle,elHf,gLh,iKj",12,0x940000140008500014021001401004145,[0x8a920406,0x330804,0x8c03,0x1c613,0x699aca16,0x2b4e14,0x440c24,0x3c5234,0x652f13bd448,0x5b8d0b55a58,0x751864,0x6d5e74,0x95a084,0x8de694,0x3e4a3,0x4dcb3,0x9de8e4,0xada4f4]⟩
  orientation := .signed 0x1644e900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000406608000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,12,8,18,0⟩,⟨0,14,18,10,0⟩,⟨0,8,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,9,6,16,2⟩,⟨12,17,22,18,8⟩,⟨8,11,15,7,4⟩,⟨8,7,7,17,3⟩,⟨8,13,17,23,4⟩,⟨8,16,23,20,4⟩,⟨8,10,20,12,4⟩,⟨9,5,5,13,1⟩,⟨9,15,14,11,5⟩,⟨9,4,11,5,1⟩,⟨7,3,7,3,1⟩]
  cuts := [.sector ⟨6, [0, 12, 14, 16, 2], 3⟩,
    .sector ⟨6, [12, 14, 16, 2, 0], 2⟩]
  tree := .box (.close 1 0x8063)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case6408 : FaceCase 12 Order12.bounds tab12 where
  index := 6408
  code := ⟨"12 bcd,ade,afg,aghib,bij,cjH,ckd,dkJF,dle,elKHf,gLJh,iKj",12,0x940002140008500014021001401004145,[0x8a920406,0x330804,0x8c03,0x1c613,0x699aca16,0x2b4e14,0x440c24,0x3c5234,0x652f13bd448,0x5b8d0b55a58,0x751864,0x6d5e74,0x95a084,0x8de694,0x3e4a3,0x4dcb3,0x4e8e3,0x564f3,0x56d23,0x5e933]⟩
  orientation := .unsigned
  cuts := [.sector ⟨2, [0, 6, 8], 2⟩,
    .sector ⟨6, [0, 12, 14, 16, 2], 1⟩,
    .sector ⟨6, [0, 12, 14, 16, 2], 2⟩,
    .sector ⟨6, [0, 12, 14, 16, 2], 3⟩,
    .sector ⟨6, [12, 14, 16, 2, 0], 1⟩,
    .sector ⟨6, [12, 14, 16, 2, 0], 2⟩,
    .sector ⟨6, [14, 16, 2, 0, 12], 1⟩,
    .sector ⟨6, [14, 16, 2, 0, 12], 2⟩,
    .sector ⟨6, [16, 2, 0, 12, 14], 1⟩,
    .sector ⟨14, [6, 20, 19, 11], 2⟩,
    .sector ⟨18, [8, 22, 21, 15, 10], 2⟩,
    .sector ⟨18, [8, 22, 21, 15, 10], 3⟩,
    .sector ⟨20, [12, 23, 19, 14], 2⟩,
    .sector ⟨22, [16, 21, 18], 1⟩,
    .fan ⟨20,23,19,14⟩]
  tree := .box (.close 20 0x10744071704174a840a8a0989086a874809374a89086a8747183867398b798a487a4a487a0869073)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case6496 : FaceCase 12 Order12.bounds tab12 where
  index := 6496
  code := ⟨"12 bcd,ade,afg,aghib,bijf,ceHk,ckd,dFl,dje,eil,fLg,hKj",12,0x910000050010100014021001411004145,[0x4520405,0x330804,0x8c03,0x1c613,0x34aca15,0x2b4e14,0x440c24,0x3c5234,0x651444,0x5d5a54,0x72d33bd1868,0x10959c65,0x6d6d2429e78,0xfbce275,0x4a083,0x46693,0xa5dea4,0x75aab4]⟩
  orientation := .unsigned
  cuts := [.sector ⟨4, [0, 10, 12], 1⟩,
    .sector ⟨4, [10, 12, 0], 1⟩,
    .sector ⟨6, [0, 12, 14, 16, 2], 1⟩,
    .sector ⟨6, [0, 12, 14, 16, 2], 3⟩,
    .sector ⟨6, [12, 14, 16, 2, 0], 1⟩,
    .sector ⟨6, [12, 14, 16, 2, 0], 2⟩,
    .sector ⟨8, [16, 18, 10, 2], 2⟩,
    .sector ⟨10, [4, 8, 15, 20], 2⟩,
    .sector ⟨14, [6, 11, 22], 1⟩]
  tree := .box (.close 4 0x8650508650836572)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case6497 : FaceCase 12 Order12.bounds tab12 where
  index := 6497
  code := ⟨"12 bcd,ade,afg,aghib,bijf,ceHk,ckd,dJF,dle,elH,fLg,iKj",12,0x940000050008100014021001411004145,[0x4520405,0x330804,0x8c03,0x1c613,0x34aca15,0x2b4e14,0x440c24,0x3c5234,0x651444,0x5d5a54,0x1d3bd1866,0x216aadc66,0x1b5b49e76,0x1eaa5e276,0x95a084,0x53e484,0x9b9694,0x8de694]⟩
  orientation := .unsigned
  cuts := [.sector ⟨6, [14, 16, 2, 0, 12], 1⟩,
    .sector ⟨8, [16, 18, 10, 2], 2⟩,
    .sector ⟨18, [22, 15, 8], 1⟩,
    .sector ⟨20, [10, 23, 12], 1⟩]
  tree := .box (.close 1 0xb875)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case6499 : FaceCase 12 Order12.bounds tab12 where
  index := 6499
  code := ⟨"12 bcd,ade,afg,aghib,bijf,cej,ckd,dJl,dle,eHkf,gjL,hKi",12,0x850001040008500014001001411004145,[0x4520405,0x330804,0x8c03,0x1c613,0x34aca15,0x2b4e14,0x440c24,0x3c5234,0xca49445,0xb9d5a55,0x74d31bd1868,0x859c64,0x6d6d0449e78,0x7de274,0x2a483,0x4d693,0xb566e4,0x952ef4]⟩
  orientation := .unsigned
  cuts := [.sector ⟨6, [12, 14, 16, 2, 0], 2⟩,
    .sector ⟨6, [12, 14, 16, 2, 0], 3⟩,
    .sector ⟨6, [14, 16, 2, 0, 12], 1⟩,
    .sector ⟨6, [16, 2, 0, 12, 14], 1⟩,
    .sector ⟨8, [2, 16, 18, 10], 2⟩,
    .sector ⟨8, [16, 18, 10, 2], 1⟩,
    .sector ⟨14, [6, 19, 22], 1⟩,
    .sector ⟨18, [15, 20, 10, 8], 2⟩,
    .sector ⟨20, [12, 18, 23], 1⟩]
  tree := .box (.close 5 0x98758594986398619631)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case6503 : FaceCase 12 Order12.bounds tab12 where
  index := 6503
  code := ⟨"12 bcd,ade,afg,aghib,bijf,cejH,ckd,dkF,dle,elf,gLh,iKj",12,0x940000140000500014021001411004145,[0x4520405,0x330804,0x8c03,0x1c613,0x34aca15,0x2b4e14,0x440c24,0x3c5234,0x652f13bd448,0x5b8d0b55a58,0x751864,0x6d5e74,0x95a084,0x2a483,0x4d693,0x8de694,0xfada4a5,0x13bd1cb5]⟩
  orientation := .unsigned
  cuts := [.sector ⟨4, [0, 10, 12], 1⟩,
    .sector ⟨4, [10, 12, 0], 1⟩,
    .sector ⟨6, [0, 12, 14, 16, 2], 1⟩,
    .sector ⟨6, [0, 12, 14, 16, 2], 3⟩,
    .sector ⟨6, [12, 14, 16, 2, 0], 2⟩,
    .sector ⟨8, [16, 18, 10, 2], 2⟩,
    .sector ⟨14, [6, 20, 11], 2⟩]
  tree := .box (.close 4 0x8650508665835083)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case6504 : FaceCase 12 Order12.bounds tab12 where
  index := 6504
  code := ⟨"12 bcd,ade,afg,aghib,bijf,cejH,ckd,dkF,dlje,eilf,gLh,iKj",12,0x940000140010500014021001411004145,[0x4520405,0x330804,0x8c03,0x1c613,0x34aca15,0x2b4e14,0x440c24,0x3c5234,0x652f13bd448,0x5b8d0b55a58,0x751864,0x6d5e74,0x4a083,0x2a483,0x4d693,0x46693,0xfada4a5,0x13bd1cb5,0x4ad03,0x5e713]⟩
  orientation := .unsigned
  cuts := [.sector ⟨6, [14, 16, 2, 0, 12], 1⟩,
    .sector ⟨10, [8, 18, 15, 4], 2⟩,
    .sector ⟨20, [23, 14, 12], 1⟩,
    .fan ⟨18,8,16,22⟩]
  tree := .box (.close 1 0xb784)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case6507 : FaceCase 12 Order12.bounds tab12 where
  index := 6507
  code := ⟨"12 bcd,ade,afg,aghib,bijf,cejH,ckd,dlF,dje,eiKLf,gJl,hkJ",12,0x610002040010500014021001411004145,[0x4520405,0x330804,0x8c03,0x1c613,0x34aca15,0x2b4e14,0x440c24,0x3c5234,0x652713bd448,0x5b8d0955a58,0xeb51865,0xdadde75,0x4a083,0x2a483,0x4d693,0x46693,0x7de4a4,0x9d9cb4,0x5eb23,0x52d33]⟩
  orientation := .unsigned
  cuts := [.sector ⟨4, [0, 10, 12], 1⟩,
    .sector ⟨4, [10, 12, 0], 1⟩,
    .sector ⟨6, [0, 12, 14, 16, 2], 1⟩,
    .sector ⟨6, [0, 12, 14, 16, 2], 3⟩,
    .sector ⟨6, [12, 14, 16, 2, 0], 2⟩,
    .sector ⟨14, [6, 22, 11], 2⟩,
    .fan ⟨18,10,8,16⟩]
  tree := .box (.close 3 0x806565835083)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case6510 : FaceCase 12 Order12.bounds tab12 where
  index := 6510
  code := ⟨"12 bcd,ade,afg,aghib,bijf,cejk,ckd,dJl,dle,eHf,fLg,hKi",12,0x850000050008500014001001411004145,[0x4520405,0x330804,0x8c03,0x1c613,0x34aca15,0x2b4e14,0x440c24,0x3c5234,0x651444,0x5d5a54,0x74d31bd1868,0x859c64,0x6d6d0449e78,0x7de274,0x2a483,0x4d693,0x14bbe4a5,0x1375aab5]⟩
  orientation := .signed 0x18b0cb00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000406608000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,14,8,10,0⟩,⟨0,8,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,11,6,16,2⟩,⟨6,12,16,8,2⟩,⟨14,16,18,10,8⟩,⟨8,10,20,12,4⟩,⟨11,17,14,22,6⟩,⟨12,13,7,15,8⟩,⟨12,9,21,13,5⟩,⟨12,5,13,7,1⟩,⟨10,7,17,9,3⟩,⟨10,15,9,19,6⟩,⟨9,4,11,5,1⟩,⟨5,3,1,7,3⟩]
  cuts := [.sector ⟨6, [0, 12, 14, 16, 2], 3⟩,
    .sector ⟨6, [12, 14, 16, 2, 0], 2⟩]
  tree := .box (.close 1 0x8063)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case6511 : FaceCase 12 Order12.bounds tab12 where
  index := 6511
  code := ⟨"12 bcd,ade,afg,aghib,bijf,cejk,ckd,dJl,dle,eHkf,fjLg,hKi",12,0x850001050008500014001001411004145,[0x4520405,0x330804,0x8c03,0x1c613,0x34aca15,0x2b4e14,0x440c24,0x3c5234,0x651444,0x5d5a54,0x74d31bd1868,0x859c64,0x6d6d0449e78,0x7de274,0x2a483,0x4d693,0x524a3,0x4eab3,0xb566e4,0x952ef4]⟩
  orientation := .unsigned
  cuts := [.sector ⟨6, [12, 14, 16, 2, 0], 2⟩,
    .sector ⟨6, [12, 14, 16, 2, 0], 3⟩,
    .sector ⟨6, [16, 2, 0, 12, 14], 1⟩,
    .sector ⟨8, [2, 16, 18, 10], 2⟩,
    .sector ⟨8, [16, 18, 10, 2], 1⟩,
    .sector ⟨14, [6, 19, 22], 1⟩,
    .sector ⟨20, [18, 23, 12, 10], 2⟩]
  tree := .box (.close 2 0x96839861)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

end LinePackings.DirectSubgraphs.Order12Faces
