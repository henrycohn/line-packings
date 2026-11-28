module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Ordered-face Gram exclusions for 12 lines

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12Faces
open Census Census.PackedDisk RankThreeGram

def case6513 : FaceCase 12 Order12.bounds tab12 where
  index := 6513
  code := ⟨"12 bcd,ade,afg,aghib,bijf,cejk,clhd,dgKi,dhje,eiLf,fLH,gJK",12,0xa04000210010500414041001411004145,[0x4520405,0x330804,0x8c03,0x1c613,0x34aca15,0x2b4e14,0x440c24,0x3c5234,0x65a717d1448,0x5d5d095da58,0x39863,0x41c63,0x35e73,0x3e273,0x4a083,0x2a483,0x4d693,0x46693,0xa5e4a4,0x9daab4,0x756cc4,0xbd1ed4]⟩
  orientation := .unsigned
  cuts := [.sector ⟨6, [0, 12, 14, 16, 2], 2⟩,
    .sector ⟨6, [14, 16, 2, 0, 12], 2⟩,
    .sector ⟨8, [2, 16, 18, 10], 2⟩,
    .sector ⟨10, [4, 8, 18, 20], 2⟩,
    .sector ⟨12, [4, 22, 14, 6], 2⟩,
    .sector ⟨16, [14, 18, 8, 6], 1⟩]
  tree := .box (.close 2 0x97212170)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case6514 : FaceCase 12 Order12.bounds tab12 where
  index := 6514
  code := ⟨"12 bcd,ade,afg,aghib,bijf,cejkH,cld,dKF,dje,eiLf,fLH,gJK",12,0xa04000210010500014021001411004145,[0x4520405,0x330804,0x8c03,0x1c613,0x34aca15,0x2b4e14,0x440c24,0x3c5234,0x65a713bd448,0x5b8d095da58,0xead9865,0xdbd1e75,0x4a083,0x2a483,0x4d693,0x46693,0xa5e4a4,0x3e8a3,0x55cb3,0x9daab4]⟩
  orientation := .unsigned
  cuts := [.sector ⟨6, [12, 14, 16, 2, 0], 1⟩,
    .sector ⟨10, [4, 8, 18, 20, 15], 4⟩]
  tree := .box (.close 1 0x7062)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case6515 : FaceCase 12 Order12.bounds tab12 where
  index := 6515
  code := ⟨"12 bcd,ade,afg,aghib,bijf,cejkH,cld,dKF,dje,eiLkf,fjLH,gJK",12,0xa04001210010500014021001411004145,[0x4520405,0x330804,0x8c03,0x1c613,0x34aca15,0x2b4e14,0x440c24,0x3c5234,0x65a713bd448,0x5b8d095da58,0xead9865,0xdbd1e75,0x4a083,0x2a483,0x4d693,0x46693,0x524a3,0x3e8a3,0x55cb3,0x4eab3,0x52f23,0x5ab33]⟩
  orientation := .unsigned
  cuts := [.sector ⟨6, [0, 12, 14, 16, 2], 2⟩,
    .sector ⟨6, [12, 14, 16, 2, 0], 1⟩,
    .sector ⟨6, [12, 14, 16, 2, 0], 3⟩,
    .sector ⟨6, [14, 16, 2, 0, 12], 2⟩,
    .sector ⟨8, [2, 16, 18, 10], 2⟩,
    .sector ⟨10, [4, 8, 18, 20, 15], 4⟩,
    .sector ⟨22, [12, 19, 21], 1⟩,
    .fan ⟨20,15,10,18⟩]
  tree := .box (.close 2 0x97617620)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case6539 : FaceCase 12 Order12.bounds tab12 where
  index := 6539
  code := ⟨"12 bcd,ade,afg,aghib,bijf,cek,ckJd,dli,dhe,elG,fLg,hKj",12,0x910000050002100414001001411004145,[0x4520405,0x330804,0x8c03,0x1c613,0x34aca15,0x2b4e14,0x440c24,0x3c5234,0x651444,0x5d5a54,0x75aab4cd868,0x41c63,0x6c90aa5de78,0x3e273,0x12b3a085,0x117de695,0x9de8c4,0xada4d4]⟩
  orientation := .unsigned
  cuts := [.sector ⟨6, [12, 14, 16, 2, 0], 1⟩,
    .sector ⟨6, [12, 14, 16, 2, 0], 3⟩,
    .sector ⟨6, [14, 16, 2, 0, 12], 2⟩,
    .sector ⟨8, [2, 16, 18, 10], 2⟩,
    .sector ⟨10, [8, 20, 4], 1⟩,
    .sector ⟨12, [20, 19, 6, 4], 1⟩,
    .sector ⟨12, [20, 19, 6, 4], 2⟩,
    .sector ⟨16, [6, 14, 8], 2⟩,
    .sector ⟨16, [14, 8, 6], 1⟩,
    .sector ⟨18, [8, 22, 13], 2⟩,
    .sector ⟨22, [14, 21, 18], 1⟩,
    .sector ⟨22, [14, 21, 18], 2⟩]
  tree := .box (.close 14 0x714374a143a1a491a961a197a194a76464a3a971a194a763a1639761)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case6540 : FaceCase 12 Order12.bounds tab12 where
  index := 6540
  code := ⟨"12 bcd,ade,afg,aghib,bijf,cek,ckd,dJl,dle,eHk,fjLg,hKi",12,0x850001050008100014001001411004145,[0x4520405,0x330804,0x8c03,0x1c613,0x34aca15,0x2b4e14,0x440c24,0x3c5234,0x651444,0x5d5a54,0x74d31bd1868,0x859c64,0x6d6d0449e78,0x7de274,0x552484,0x9d5694,0xb566e4,0x952ef4]⟩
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

def case6542 : FaceCase 12 Order12.bounds tab12 where
  index := 6542
  code := ⟨"12 bcd,ade,afg,aghib,bijf,cek,ckhd,dgJ,dle,elH,fLg,iKj",12,0x940000050008100014041001411004145,[0x4520405,0x330804,0x8c03,0x1c613,0x34aca15,0x2b4e14,0x440c24,0x3c5234,0x651444,0x5d5a54,0x39863,0x85aab4cdc68,0x35e73,0x7c90aa5e278,0x95a084,0x8de694,0xe9de8c5,0x15b49ed5]⟩
  orientation := .signed 0x130b30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008266c0000000000000000000000000000000000000019b8cc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000838cc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,13,8,10,0⟩,⟨0,8,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,11,6,16,2⟩,⟨6,14,16,8,2⟩,⟨13,7,7,17,3⟩,⟨13,15,17,23,7⟩,⟨13,16,23,20,7⟩,⟨13,17,18,15,7⟩,⟨13,12,15,7,8⟩,⟨1,10,12,6,0⟩,⟨11,4,9,11,1⟩,⟨11,9,11,21,5⟩,⟨7,3,7,3,1⟩,⟨12,5,13,7,1⟩]
  cuts := [.sector ⟨6, [14, 16, 2, 0, 12], 1⟩,
    .sector ⟨14, [6, 12, 19], 2⟩]
  tree := .box (.close 2 0xb9849873)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case6641 : FaceCase 12 Order12.bounds tab12 where
  index := 6641
  code := ⟨"12 bcd,ade,afg,aghib,bijk,ckH,cld,dlF,dje,eiL,eLf,gJKh",12,0xa14000014010100014021001401004145,[0x8aa20406,0x330804,0x8c03,0x1c613,0x69aaca16,0x2b4e14,0x440c24,0x3c5234,0x65a713bd448,0x5b8d095da58,0x759864,0x6dde74,0x4a083,0xa5e484,0x46693,0x9daa94,0x7de8a4,0xad9cb4]⟩
  orientation := .signed 0x1644e900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000406608000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,13,8,20,0⟩,⟨0,16,20,10,0⟩,⟨0,8,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,9,6,16,2⟩,⟨6,12,16,8,2⟩,⟨16,11,23,15,7⟩,⟨8,7,7,17,3⟩,⟨8,14,17,19,4⟩,⟨8,15,19,22,4⟩,⟨8,10,22,12,4⟩,⟨9,5,5,13,1⟩,⟨9,17,14,11,5⟩,⟨9,4,11,5,1⟩,⟨7,3,7,3,1⟩]
  cuts := [.sector ⟨6, [0, 12, 14, 16, 2], 3⟩,
    .sector ⟨6, [12, 14, 16, 2, 0], 2⟩]
  tree := .box (.close 1 0x8063)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case6642 : FaceCase 12 Order12.bounds tab12 where
  index := 6642
  code := ⟨"12 bcd,ade,afg,aghib,bijk,ckH,cld,dlF,dje,eiLk,ejLf,gJKh",12,0xa14001014010100014021001401004145,[0x8aa20406,0x330804,0x8c03,0x1c613,0x69aaca16,0x2b4e14,0x440c24,0x3c5234,0x65a713bd448,0x5b8d095da58,0x759864,0x6dde74,0x4a083,0x52483,0x46693,0x4ea93,0x7de8a4,0xad9cb4,0x52f23,0x5ab33]⟩
  orientation := .unsigned
  cuts := [.sector ⟨6, [12, 14, 16, 2, 0], 2⟩,
    .sector ⟨6, [12, 14, 16, 2, 0], 3⟩,
    .sector ⟨6, [16, 2, 0, 12, 14], 1⟩,
    .sector ⟨8, [2, 16, 18, 20], 2⟩,
    .sector ⟨8, [2, 16, 18, 20], 3⟩,
    .sector ⟨22, [12, 19, 21, 14], 2⟩,
    .fan ⟨18,20,8,16⟩]
  tree := .box (.close 4 0xa861a19881a6a186)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case6646 : FaceCase 12 Order12.bounds tab12 where
  index := 6646
  code := ⟨"12 bcd,ade,afg,aghib,bijk,ckH,cld,dlKF,dje,eiL,eLHf,gJKh",12,0xa14000214010100014021001401004145,[0x8aa20406,0x330804,0x8c03,0x1c613,0x69aaca16,0x2b4e14,0x440c24,0x3c5234,0x65a713bd448,0x5b8d095da58,0x759864,0x6dde74,0x4a083,0xa5e484,0x46693,0x9daa94,0x3e8a3,0x55cb3,0x56ce3,0x5e8f3]⟩
  orientation := .signed 0x1644e900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000406608000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,13,8,20,0⟩,⟨0,16,20,10,0⟩,⟨0,8,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,9,6,16,2⟩,⟨6,12,16,8,2⟩,⟨13,19,23,20,8⟩,⟨8,11,15,7,4⟩,⟨8,7,7,17,3⟩,⟨8,14,17,19,4⟩,⟨8,15,19,22,4⟩,⟨8,10,22,12,4⟩,⟨9,5,5,13,1⟩,⟨9,17,14,11,5⟩,⟨9,4,11,5,1⟩,⟨7,3,7,3,1⟩,⟨15,18,21,22,9⟩]
  cuts := [.sector ⟨6, [0, 12, 14, 16, 2], 3⟩,
    .sector ⟨6, [12, 14, 16, 2, 0], 2⟩]
  tree := .box (.close 1 0x8063)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case6647 : FaceCase 12 Order12.bounds tab12 where
  index := 6647
  code := ⟨"12 bcd,ade,afg,aghib,bijk,ckH,cld,dlKF,dje,eiLk,ejHf,gJh",12,0x214001214010100014021001401004145,[0x8aa20406,0x330804,0x8c03,0x1c613,0x69aaca16,0x2b4e14,0x440c24,0x3c5234,0x65a713bd448,0x5b8d095da58,0x759864,0x6dde74,0x4a083,0x52483,0x46693,0x4ea93,0x3e8a3,0x55cb3,0xacece4,0xbca8f4]⟩
  orientation := .unsigned
  cuts := [.sector ⟨2, [0, 6, 8], 2⟩,
    .sector ⟨4, [10, 12, 0], 1⟩,
    .sector ⟨6, [0, 12, 14, 16, 2], 2⟩,
    .sector ⟨6, [0, 12, 14, 16, 2], 3⟩,
    .sector ⟨6, [12, 14, 16, 2, 0], 1⟩,
    .sector ⟨6, [12, 14, 16, 2, 0], 3⟩,
    .sector ⟨6, [14, 16, 2, 0, 12], 1⟩,
    .sector ⟨6, [14, 16, 2, 0, 12], 2⟩,
    .sector ⟨6, [16, 2, 0, 12, 14], 1⟩,
    .sector ⟨8, [2, 16, 18, 20], 2⟩,
    .sector ⟨14, [6, 22, 21, 11], 1⟩,
    .sector ⟨14, [6, 22, 21, 11], 3⟩,
    .sector ⟨14, [22, 21, 11, 6], 2⟩,
    .sector ⟨16, [6, 18, 8], 1⟩,
    .sector ⟨18, [8, 16, 23, 20], 2⟩,
    .sector ⟨18, [16, 23, 20, 8], 1⟩,
    .sector ⟨20, [8, 18, 15, 10], 2⟩,
    .sector ⟨20, [18, 15, 10, 8], 1⟩,
    .sector ⟨20, [18, 15, 10, 8], 2⟩,
    .sector ⟨22, [12, 19, 14], 1⟩,
    .fan ⟨18,20,8,16⟩]
  tree := .box (.close 30 0x80b780b4b084407174b870934091907140b8936597b4b8746593908365b974b89365b874659371839671936197b487b47183b083967197a8b48787b4)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case6648 : FaceCase 12 Order12.bounds tab12 where
  index := 6648
  code := ⟨"12 bcd,ade,afg,aghib,bijk,ckH,cld,dlKF,dje,eiLk,ejLHf,gJKh",12,0xa14001214010100014021001401004145,[0x8aa20406,0x330804,0x8c03,0x1c613,0x69aaca16,0x2b4e14,0x440c24,0x3c5234,0x65a713bd448,0x5b8d095da58,0x759864,0x6dde74,0x4a083,0x52483,0x46693,0x4ea93,0x3e8a3,0x55cb3,0x56ce3,0x5e8f3,0x52f23,0x5ab33]⟩
  orientation := .unsigned
  cuts := [.sector ⟨4, [10, 12, 0], 1⟩,
    .sector ⟨6, [12, 14, 16, 2, 0], 1⟩,
    .sector ⟨6, [12, 14, 16, 2, 0], 2⟩,
    .sector ⟨6, [12, 14, 16, 2, 0], 3⟩,
    .sector ⟨6, [14, 16, 2, 0, 12], 2⟩,
    .sector ⟨8, [2, 16, 18, 20], 1⟩,
    .sector ⟨8, [2, 16, 18, 20], 2⟩,
    .sector ⟨8, [2, 16, 18, 20], 3⟩,
    .sector ⟨14, [6, 22, 21, 11], 3⟩,
    .sector ⟨20, [8, 18, 23, 15, 10], 4⟩,
    .sector ⟨20, [18, 23, 15, 10, 8], 3⟩,
    .sector ⟨22, [12, 19, 21, 14], 2⟩,
    .fan ⟨18,23,20,8⟩,
    .fan ⟨18,20,8,16⟩,
    .fan ⟨20,23,15,10⟩]
  tree := .box (.close 7 0x71b6b1a6a186b195b19451945163)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case6846 : FaceCase 12 Order12.bounds tab12 where
  index := 6846
  code := ⟨"12 bcd,ade,afg,aghib,bjf,ceHk,ckd,dFl,dlj,eil,fLg,hKji",12,0x950000050010100004021001411004145,[0x4520405,0x330804,0x8c03,0x1c613,0x34aca15,0x2b4e14,0x8940c25,0x78cd235,0x651444,0x5d5a54,0x72d33bd1868,0x859c64,0x6d6d2429e78,0x7de274,0xa5dea4,0x75aab4,0x4ad03,0x5e713]⟩
  orientation := .signed 0x165149000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001cc32c00000000000000000000013396b000000000000000000000000000000000000000000000000000000000000000000000000000000000006288900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,12,8,10,0⟩,⟨0,8,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,11,6,16,2⟩,⟨6,16,16,18,2⟩,⟨12,13,7,15,8⟩,⟨12,14,15,10,7⟩,⟨12,15,22,21,7⟩,⟨12,9,21,13,5⟩,⟨12,5,13,7,1⟩,⟨8,10,20,12,4⟩,⟨13,7,7,17,3⟩,⟨13,17,17,23,7⟩,⟨9,4,11,5,1⟩,⟨5,3,1,7,3⟩]
  cuts := [.sector ⟨6, [12, 14, 16, 2, 0], 1⟩,
    .sector ⟨14, [6, 11, 22], 1⟩]
  tree := .box (.close 2 0xa2656573)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

end LinePackings.DirectSubgraphs.Order12Faces
